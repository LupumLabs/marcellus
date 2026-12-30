/-! # Verifier: the Laguerre rule, the wall integral and wall sources (Lean `Float`, evidence)

`laguerreWallCheck NTRIALS SEED` prints: P7 lemma (zeros of Σ c_j (t + a_j)^(-s) against sign
changes, NTRIALS trials); P7 arc (|X - p|² affine along the arc, zeros of V - h and of dV/dt
against sign changes); P3 wall integral (Poisson integral of a far charge over the wall plane,
midpoint rule, against 1/|x - p|) and Stewart's form (*); P5 single sources (inside Δ every
sampled point is in K, outside none, concavity of φ on the whole u-quadrant).

Backs the verifier's verdicts on P3, P5, P7 in `reports/AnalysisCheck.txt`, section 1. Written
by the verifier of round one (fifteenth session) as `V2.lean`. Compile from `proofs/` to a
binary under `$TMPDIR`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Analysis.LaguerreWallCheck

structure Rng where
  s : UInt64

def Rng.next (g : Rng) : Float × Rng :=
  let s := g.s * 6364136223846793005 + 1442695040888963407
  ((s >>> 11).toFloat / 9007199254740992.0, ⟨s⟩)

def sq (x : Float) : Float := x*x

def absf (x : Float) : Float := if x < 0.0 then -x else x

def signChanges (cs : Array Float) : Nat := Id.run do
  let mut last := 0.0
  let mut n := 0
  for c in cs do
    if c != 0.0 then
      if last * c < 0.0 then n := n + 1
      last := c
  return n

-- insertion sort of pairs by first component
def sortPairs (a : Array (Float × Float)) : Array (Float × Float) :=
  a.qsort (fun p q => p.1 < q.1)

end Max.Hypotheses.PolyMax.Scratch.Maxima.Analysis.LaguerreWallCheck

open Max.Hypotheses.PolyMax.Scratch.Maxima.Analysis.LaguerreWallCheck in
def main (args : List String) : IO Unit := do
  let geti (i : Nat) (d : Nat) : Nat := (args[i]? >>= String.toNat?).getD d
  let nTr := geti 0 2000
  let seed := geti 1 1
  let mut g : Rng := ⟨UInt64.ofNat (seed * 104729 + 7)⟩
  -- A: the lemma
  let mut violA := 0
  let mut sharpA := 0
  let nGrid := 4000
  for _ in [0:nTr] do
    let (un, g1) := g.next
    let (us, g2) := g1.next
    g := g2
    let n := 2 + (un*6.0).floor.toUInt64.toNat
    let s := if us < 0.33 then 0.5 else if us < 0.66 then 1.5 else 0.1 + 4.0*(us - 0.66)
    let mut pr : Array (Float × Float) := #[]
    for _ in [0:n] do
      let (u1, g1) := g.next
      let (u2, g2) := g1.next
      g := g2
      pr := pr.push (10.0*u1, 2.0*u2 - 1.0)
    pr := sortPairs pr
    let v := signChanges (pr.map (·.2))
    let a1 := pr[0]!.1
    let mut z := 0
    let mut last := 0.0
    for i in [0:nGrid] do
      let t := -a1 + Float.exp (-14.0 + 28.0*i.toFloat/nGrid.toFloat)
      let mut phi := 0.0
      for p in pr do phi := phi + p.2 * Float.exp (-s * Float.log (t + p.1))
      if phi != 0.0 then
        if last*phi < 0.0 then z := z + 1
        last := phi
    if z > v then violA := violA + 1
    if z == v then sharpA := sharpA + 1
  IO.println (s!"P7 lemma: {nTr} trials, zeros found > sign changes in {violA}; zeros = sign " ++
    s!"changes in {sharpA}")
  -- B: the arc statement, for V - h and for dV/dt
  let mut violB := 0
  let mut violB' := 0
  let mut affErr := 0.0
  let mut maxZ := 0
  let mut maxZ' := 0
  for _ in [0:nTr] do
    let (un, g1) := g.next
    g := g1
    let n := 3 + (un*5.0).floor.toUInt64.toNat
    let mut sx : Array Float := #[]
    let mut sy : Array Float := #[]
    let mut ch : Array Float := #[]
    for _ in [0:n] do
      let (u1, g1) := g.next
      let (u2, g2) := g1.next
      let (u3, g3) := g2.next
      g := g3
      sx := sx.push (4.0*u1 - 2.0)
      sy := sy.push (4.0*u2 - 2.0)
      ch := ch.push (2.0*u3 - 1.0)
    let (a1, g1) := g.next
    let (a2, g2) := g1.next
    let (a3, g3) := g2.next
    let (b1, g4) := g3.next
    let (b2, g5) := g4.next
    let (b3, g6) := g5.next
    let (uh, g7) := g6.next
    g := g7
    let x1 := 4.0*a1 - 2.0
    let y1 := 4.0*a2 - 2.0
    -- half of the trials start in the plane
    let z1 := if a3 < 0.5 then 0.0 else 2.0*(a3 - 0.5)
    let x2 := 4.0*b1 - 2.0
    let y2 := 4.0*b2 - 2.0
    let z2 := if b3 < 0.5 then 0.0 else 2.0*(b3 - 0.5)
    let hh := 3.0*(uh - 0.5)
    let dd := (x1-x2)*(x1-x2) + (y1-y2)*(y1-y2)
    let vAt (t : Float) : Float := Id.run do
      let X := (1.0-t)*x1 + t*x2
      let Y := (1.0-t)*y1 + t*y2
      let Z2 := (1.0-t)*z1*z1 + t*z2*z2 + t*(1.0-t)*dd
      let mut v := 0.0
      for k in [0:n] do
        v := v + ch[k]! / Float.sqrt ((X - sx[k]!)*(X - sx[k]!) + (Y - sy[k]!)*(Y - sy[k]!) + Z2)
      return v
    -- affine property at t = 0.3 for site 0
    let t0 := 0.3
    let X := (1.0-t0)*x1 + t0*x2
    let Y := (1.0-t0)*y1 + t0*y2
    let Z2 := (1.0-t0)*z1*z1 + t0*z2*z2 + t0*(1.0-t0)*dd
    let d1 := sq (x1 - sx[0]!) + sq (y1 - sy[0]!) + z1*z1
    let d2 := sq (x2 - sx[0]!) + sq (y2 - sy[0]!) + z2*z2
    affErr := max affErr (absf (sq (X - sx[0]!) + sq (Y - sy[0]!) + Z2 - ((1.0-t0)*d1 + t0*d2)))
    -- sign sequences
    let mut pr : Array (Float × Float) := #[(1.0, -hh)]
    let mut pr' : Array (Float × Float) := #[]
    for k in [0:n] do
      let e1 := Float.sqrt (sq (x1 - sx[k]!) + sq (y1 - sy[k]!) + z1*z1)
      let e2 := Float.sqrt (sq (x2 - sx[k]!) + sq (y2 - sy[k]!) + z2*z2)
      let rho := e1/e2
      pr := pr.push (rho, ch[k]!)
      pr' := pr'.push (rho, if rho < 1.0 then ch[k]! else -ch[k]!)
    let v := signChanges ((sortPairs pr).map (·.2))
    let v' := signChanges ((sortPairs pr').map (·.2))
    let mut z := 0
    let mut z' := 0
    let mut last := 0.0
    let mut last' := 0.0
    let mut prev := 0.0
    for i in [0:nGrid] do
      let tau := Float.exp (-12.0 + 24.0*i.toFloat/nGrid.toFloat)
      let t := tau/(1.0 + tau)
      let val := vAt t
      let w := val - hh
      if w != 0.0 then
        if last*w < 0.0 then z := z + 1
        last := w
      if i > 0 then
        let dv := val - prev
        if dv != 0.0 then
          if last'*dv < 0.0 then z' := z' + 1
          last' := dv
      prev := val
    if z > v then violB := violB + 1
    if z' > v' then violB' := violB' + 1
    maxZ := max maxZ z
    maxZ' := max maxZ' z'
  IO.println (s!"P7 arc: {nTr} trials; |X - p|^2 affine: max error {affErr}; zeros of V - h > " ++
    s!"sign changes in {violB} (max zeros {maxZ}); zeros of dV/dt > sign changes in " ++
    s!"{violB'} (max {maxZ'})")
  -- C: wall integral of P3
  let mut errC := 0.0
  let nq := 500
  for _ in [0:8] do
    let (u1, g1) := g.next
    let (u2, g2) := g1.next
    let (u3, g3) := g2.next
    let (u4, g4) := g3.next
    g := g4
    let p := 4.0*u1 - 2.0
    let eta := 0.1 + 2.0*u2
    let x := 4.0*u3 - 2.0
    let y := 0.1 + 2.0*u4
    let mut sum := 0.0
    for i in [0:nq] do
      let cc := (i.toFloat + 0.5)/nq.toFloat
      let rho := eta*Float.sqrt (1.0/(cc*cc) - 1.0)
      for j in [0:nq] do
        let ph := 2.0*3.141592653589793*(j.toFloat + 0.5)/nq.toFloat
        let tau := p + rho*Float.cos ph
        let zeta := rho*Float.sin ph
        sum := sum + 1.0/Float.sqrt ((x - tau)*(x - tau) + y*y + zeta*zeta)
    let integral := sum/(nq.toFloat*nq.toFloat)      -- (1/2pi) * dc * dphi
    let exact := 1.0/Float.sqrt ((x - p)*(x - p) + (y + eta)*(y + eta))
    errC := max errC (absf (integral - exact)/exact)
  IO.println s!"P3 wall integral (8 cases, {nq}x{nq} midpoint rule): max relative error {errC}"
  -- D: P5, single wall sources: Stewart form, sign of Hess_u phi and of F
  let mut errD := 0.0
  let mut inside := 0
  let mut insideBad := 0
  let mut outside := 0
  let mut outsideBad := 0
  let mut cvBad := 0
  let mut cvN := 0
  for _ in [0:nTr] do
    let (u1, g1) := g.next
    let (u2, g2) := g1.next
    let (u3, g3) := g2.next
    let (u4, g4) := g3.next
    let (u5, g5) := g4.next
    let (u6, g6) := g5.next
    g := g6
    let tau := 3.0*u1 - 1.5
    let zeta := 2.0*u2
    let x := 4.0*u3 - 2.0
    let y := 0.05 + 2.0*u4
    let la := (1.0 - tau)/2.0
    let lb := (1.0 + tau)/2.0
    let ka := zeta*zeta + tau*tau - 1.0
    let ua := 1.0/Float.sqrt ((x+1.0)*(x+1.0) + y*y)
    let ub := 1.0/Float.sqrt ((x-1.0)*(x-1.0) + y*y)
    let phiU (a b : Float) : Float := 1.0/Float.sqrt (la/(a*a) + lb/(b*b) + ka)
    let direct := 1.0/Float.sqrt ((x - tau)*(x - tau) + y*y + zeta*zeta)
    errD := max errD (absf (phiU ua ub - direct)/direct)
    let h := 1e-4*min ua ub
    let f0 := phiU ua ub
    let fa := (phiU (ua+h) ub - phiU (ua-h) ub)/(2.0*h)
    let fb := (phiU ua (ub+h) - phiU ua (ub-h))/(2.0*h)
    let faa := (phiU (ua+h) ub + phiU (ua-h) ub - 2.0*f0)/(h*h)
    let fbb := (phiU ua (ub+h) + phiU ua (ub-h) - 2.0*f0)/(h*h)
    let fab := (phiU (ua+h) (ub+h) - phiU (ua+h) (ub-h) - phiU (ua-h) (ub+h) +
      phiU (ua-h) (ub-h))/(4.0*h*h)
    let negdef := faa + fbb < 0.0 && faa*fbb - fab*fab > 1e-6*(absf (faa*fbb) + fab*fab)
    let inKp := fa > 0.0 && fb > 0.0 && negdef
    let marg := min (min la lb) ka
    if marg > 0.02 then
      inside := inside + 1
      if !inKp then insideBad := insideBad + 1
      -- midpoint concavity of the extension on the whole quadrant
      let va := 0.05 + 5.0*u5
      let vb := 0.05 + 5.0*u6
      cvN := cvN + 1
      if phiU ((ua+va)/2.0) ((ub+vb)/2.0) < (phiU ua ub + phiU va vb)/2.0 - 1e-12 then
        cvBad := cvBad + 1
    else if marg < -0.02 then
      outside := outside + 1
      if inKp then outsideBad := outsideBad + 1
  IO.println s!"P5 Stewart form (*): max relative error {errD}"
  IO.println (s!"P5 single source: inside Delta {inside} points, not in K {insideBad}; outside " ++
    s!"Delta {outside} points, in K {outsideBad}; concavity on the quadrant fails " ++
    s!"{cvBad} of {cvN}")
