/-! # Estimating the incidence of cubic maxima by sampling the stationary point

Float evidence only. Run with two arguments N SEED. For each of the six cubic
sampling boxes in Probe 3.3, use N draws with the same seed and print the number
of planted maxima, the number with linear part in the box, the estimated mean
number of maxima per uniformly drawn model and a nominal standard error. The
count is restricted to the annulus 1/8 < r < 8. See reports/Correction.txt for
the change of variables and limitations. No external data files are used.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Corner.Sampling

/-- One xorshift64* step, using the generator and seeding in CheckCorner. -/
def draw (s : UInt64) : UInt64 × Float :=
  let a := s ^^^ (s >>> 12)
  let b := a ^^^ (a <<< 25)
  let c := b ^^^ (b >>> 27)
  let n := (c * 2685821657736338717) >>> 11
  (c, 2.0 * (n.toFloat / 9007199254740992.0) - 1.0)

/-- Draw the point and the quadratic coefficients. Solve for the linear
coefficients and weight the stationary point by the absolute Jacobian. -/
def estimate (n seed : Nat) (scale cap : Float) : IO Unit := do
  let mut rng := (seed.toUInt64 + 1) * 0x9E3779B97F4A7C15
  let mut kept := 0
  let mut inside := 0
  let mut total := 0.0
  let mut totalSq := 0.0
  let logRange := Float.log 64.0
  let turn := 2.0 * Float.acos (-1.0)
  let cut := scale * scale
  for _ in [0:n] do
    let (s, sign) := draw rng
    let (s, rad) := draw s
    let (s, angle) := draw s
    let (s, h₁) := draw s
    let (s, h₂) := draw s
    let (s, tr) := draw s
    -- Keep the same eight draws per trial as the cubic branch of CheckCorner.plant.
    let (s, _) := draw s
    let (s, _) := draw s
    rng := s
    let c := if sign > 0.0 then 1.0 else -1.0
    let r := 0.125 * Float.exp (logRange * 0.5 * (rad + 1.0))
    let x := r * Float.cos (turn * 0.5 * angle)
    let y := r * Float.sin (turn * 0.5 * angle)
    let a := scale*h₁
    let b := scale*h₂
    let d := 0.5 * (cap * 0.5 * (tr + 1.0) - a)
    let q := 1.0 / (r*r*r)
    let u := 3.0 * y*y*q / (r*r)
    let A := d - 3.0*c*x + q
    let B := b - 3.0*c*y - 3.0*x*y*q / (r*r)
    let hxx := a + 2.0*d - 2.0*A + u
    let hyy := A - u
    let det := hxx*hyy - B*B
    if hxx >= 0.0 || det <= 0.0 then continue
    kept := kept + 1
    let gx := c*(3.0*x*x - 1.5*y*y) + a*x + b*y + q*x
    let gy := b*x + A*y
    if gx.abs > cut || gy.abs > cut then continue
    inside := inside + 1
    let weight := turn * logRange * r*r * det / (4.0 * cut*cut)
    total := total + weight
    totalSq := totalSq + weight*weight
  let mean := total / n.toFloat
  let err := Float.sqrt ((totalSq / n.toFloat - mean*mean) / n.toFloat)
  IO.println s!"scale={scale} cap={cap} planted={kept} inside={inside} mean={mean} se={err}"

/-- Six cubic boxes. The cap is the upper endpoint of the trace interval. -/
def run (n seed : Nat) : IO Unit := do
  for (scale, cap) in [(1.0, 0.0), (0.3, 0.0), (3.0, 0.0), (1.0, 1.0),
      (0.3, 0.9), (3.0, 0.9)] do
    estimate n seed scale cap

end Max.Hypotheses.PolyMax.Scratch.Maxima.Corner.Sampling

/-- Use a positive trial count and a natural number seed. -/
def main (args : List String) : IO Unit := do
  match args with
  | [n, s] =>
    if n.toNat! > 0 then
      Max.Hypotheses.PolyMax.Scratch.Maxima.Corner.Sampling.run n.toNat! s.toNat!
  | _ => IO.println "usage: Sampling N SEED"
