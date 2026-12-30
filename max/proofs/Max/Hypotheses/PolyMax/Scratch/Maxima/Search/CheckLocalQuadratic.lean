/-! # Verifier: root count of the local quadratic model (Lean `Float`, evidence only)

`vloc [nMu] [nL] [nA]` (defaults 100, 120, 60) counts the critical points of
h(w) = wᵀ M w / 2 + L·w + 1 / |w|, M = diag(mu1, mu2), mu1 + mu2 = -1, as the roots of phi on a
composite t-grid, classifies each by the explicit Hessian and cross-checks the determinant and
trace formulas. The scan has nMu values of mu1 in [-0.5, 60], nL values of |L| in [10⁻⁶, 10⁴] and
nA angles; it prints the histograms of maxima and critical points and the last case with two
maxima.

Backs, in `reports/SearchCheck.txt`: C6 (the local quadratic model can have two maxima).

Written in the fifteenth session (round one of the attack on M ≤ m); see `README.md` in this
directory for the claims, the records and the commands. Compile from `proofs/` to a binary under
`$TMPDIR`, never in the tree.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Search.CheckLocalQuadratic

-- Local quadratic model h = w^T M w / 2 + L.w + 1/|w|, M = diag(mu1, mu2), mu1 + mu2 = -1.
-- Critical points <-> roots t = |w|^-3 of phi(t) = L1^2/(t-mu1)^2 + L2^2/(t-mu2)^2 - t^(-2/3).
-- Independent check: count roots on a composite grid; classify each root by the explicit Hessian
-- (not by the det formula), and cross-check the det formula.

def phiF (A B m1 m2 t : Float) : Float :=
  A/((t-m1)*(t-m1)) + B/((t-m2)*(t-m2)) - Float.pow t (-2.0/3.0)

def bisect (A B m1 m2 a b : Float) : Float := Id.run do
  let mut lo := a; let mut hi := b
  let flo := phiF A B m1 m2 lo
  for _ in [0:200] do
    let mid := (lo + hi)/2.0
    let fm := phiF A B m1 m2 mid
    if (fm < 0.0) == (flo < 0.0) then lo := mid else hi := mid
  return (lo + hi)/2.0

-- classify the critical point with t: w_i = L_i/(t - mu_i); Hessian = diag(mu - t) + 3 t^(5/3) w
-- w^T
-- (kind 0 max 1 min 2 saddle, detFormulaRelErr, t)
def classT (L1 L2 m1 m2 t : Float) : Nat × Float × Float :=
  let w1 := L1/(t - m1); let w2 := L2/(t - m2)
  let r2 := w1*w1 + w2*w2
  let r := Float.sqrt r2
  let ir5 := 1.0/(r2*r2*r)
  let ir3 := 1.0/(r2*r)
  let hxx := m1 - ir3 + 3.0*w1*w1*ir5
  let hyy := m2 - ir3 + 3.0*w2*w2*ir5
  let hxy := 3.0*w1*w2*ir5
  let det := hxx*hyy - hxy*hxy
  let tr := hxx + hyy
  -- formula
  let A := L1*L1; let B := L2*L2
  let dphi := -2.0*A/((t-m1)*(t-m1)*(t-m1)) - 2.0*B/((t-m2)*(t-m2)*(t-m2)) +
    (2.0/3.0)*Float.pow t (-5.0/3.0)
  let detF := (m1 - t)*(m2 - t)*1.5*Float.pow t (5.0/3.0)*dphi
  let err := (det - detF).abs / (det.abs + detF.abs + 1e-300)
  let k := if det > 0.0 then (if tr < 0.0 then 0 else 1) else 2
  (k, err, tr - (t - 1.0))

end Max.Hypotheses.PolyMax.Scratch.Maxima.Search.CheckLocalQuadratic

open Max.Hypotheses.PolyMax.Scratch.Maxima.Search.CheckLocalQuadratic in
def main (args : List String) : IO Unit := do
  let nMu := (args.getD 0 "100").toNat!
  let nL := (args.getD 1 "120").toNat!
  let nA := (args.getD 2 "60").toNat!
  let muMax := 60.0
  -- t grid: log grid plus refinement near the pole t = mu1 when mu1 > 0
  let mut base : Array Float := #[]
  for i in [0:4001] do
    base := base.push (Float.pow 10.0 (-15.0 + 22.0 * i.toFloat / 4000.0))
  let mut hist : Array Nat := Array.replicate 8 0
  let mut histCP : Array Nat := Array.replicate 12 0
  let mut maxErr := 0.0
  let mut maxTrErr := 0.0
  let mut worst := ""
  let mut nMaxPos := 0
  for im in [0:nMu] do
    -- mu1 in [-0.5, muMax]: dense near 0
    let u := im.toFloat / (nMu - 1).toFloat
    let m1 := -0.5 + (muMax + 0.5) * (Float.pow 10.0 (3.0*u) - 1.0) / 999.0
    let m2 := -1.0 - m1
    let mut grid := base
    if m1 > 0.0 then
      for j in [0:600] do
        let d := m1 * Float.pow 10.0 (-14.0 + 14.0 * j.toFloat / 599.0)
        grid := grid.push (m1 - d * 0.999)
        grid := grid.push (m1 + d)
      grid := grid.qsort (· < ·)
    for il in [0:nL] do
      let Lm := Float.pow 10.0 (-6.0 + 10.0 * il.toFloat / (nL - 1).toFloat)
      for ia in [0:nA] do
        let an := 1.5707963267948966 * (ia.toFloat + 0.5) / nA.toFloat
        let L1 := Lm * Float.cos an; let L2 := Lm * Float.sin an
        let A := L1*L1; let B := L2*L2
        let mut prev := phiF A B m1 m2 grid[0]!
        let mut nmx := 0; let mut ncp := 0
        for j in [1:grid.size] do
          let t := grid[j]!
          let cur := phiF A B m1 m2 t
          if (cur < 0.0) != (prev < 0.0) && cur.isFinite && prev.isFinite then
            let tr := bisect A B m1 m2 grid[j-1]! t
            let (k, err, terr) := classT L1 L2 m1 m2 tr
            ncp := ncp + 1
            if err > maxErr && err.isFinite then maxErr := err
            if terr.abs > maxTrErr then maxTrErr := terr.abs
            if k == 0 then nmx := nmx + 1
          prev := cur
        hist := hist.modify (min nmx 7) (· + 1)
        histCP := histCP.modify (min ncp 11) (· + 1)
        if nmx >= 1 && m1 > 0.0 then nMaxPos := nMaxPos + 1
        if nmx >= 2 then worst := s!"mu1={m1} L=({L1},{L2}) nmax={nmx}"
  IO.println s!"loc: nMu={nMu} nL={nL} nA={nA} mu1 in [-0.5,{muMax}] |L| in [1e-6,1e4]"
  IO.println s!"  histogram of #maxima: {hist}"
  IO.println s!"  histogram of #critical points: {histCP}"
  IO.println s!"  cases with a maximum and mu1 > 0 (saddle background): {nMaxPos}"
  IO.println s!"  det-formula max rel err {maxErr}; trace = t - 1 max abs err {maxTrErr}"
  IO.println s!"  last case with >= 2 maxima: {worst}"
