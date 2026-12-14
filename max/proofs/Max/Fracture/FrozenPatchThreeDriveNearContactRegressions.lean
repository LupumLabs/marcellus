import Mathlib.Tactic.Eval
import Max.Fracture.FrozenPatchRationalHeatWords
import Max.Fracture.FrozenPatchThreeDrive

/-! # Exact three-drive witnesses near both contacts

The two near-contact recipes use small rational seeds and fixed sequences of affine
Tate-curve operations. The resulting three drives determine the weights by
interpolation. The existing division-free integer checker verifies the final
rows and their target heat.
-/

namespace Max.FrozenPatchThreeDriveNearContactRegressions

open FrozenPatchRationalHeatWords
open FrozenPatchThreeDrive (interpolate)
set_option autoImplicit false

private structure Tate where
  e : ℚ
  h : ℚ

private abbrev Point := ℚ × ℚ
private abbrev Triple := ℚ × ℚ × ℚ

/-- The affine group formulas for `y² + e*x*y + h*y = x³`, with only
the finite chart needed by these two recipes. -/
private def Tate.add (curve : Tate) (p q : Point) : Option Point :=
  let (x, y) := p
  let (u, v) := q
  let tangent := x = u
  let (numerator, denominator) :=
    if tangent then (3*x^2 - curve.e*y, 2*y + curve.e*x + curve.h) else (v-y, u-x)
  if (tangent ∧ y ≠ v) ∨ denominator = 0 then none else
    let slope := numerator / denominator
    let intercept := y - slope*x
    let z := slope^2 + curve.e*slope - x - u
    some (z, -(slope + curve.e)*z - intercept - curve.h)

private def Tate.triple (curve : Tate) (p : Point) : Option Point := do
  let p₂ ← curve.add p p
  curve.add p p₂

private def Tate.quintuple (curve : Tate) (p : Point) : Option Point := do
  let p₂ ← curve.add p p
  let p₄ ← curve.add p₂ p₂
  curve.add p p₄

private def sortedRoots (a b t : ℚ) : List ℚ :=
  [a, b, t, -a-b-t].mergeSort (fun x y => decide (x ≤ y))

/-- The lower witness uses `3P - 19Q` on the integral model. -/
private def nearLowerNodes : Option Triple := do
  let curve : Tate := ⟨-174, 81868⟩
  let p : Point := (-8052, -907924)
  let q : Point := (3630044/25, -5519087332/125)
  let n : Point := (q.1, -q.2 - curve.e*q.1 - curve.h)
  let p₃ ← curve.triple p
  let n₂ ← curve.add n n
  let n₃ ← curve.add n n₂
  let n₄ ← curve.add n₂ n₂
  let n₈ ← curve.add n₄ n₄
  let n₁₆ ← curve.add n₈ n₈
  let n₁₉ ← curve.add n₃ n₁₆
  let (x, y) ← curve.add p₃ n₁₉
  if x = 0 then none else
    let r : ℚ := 29/40
    let [_, a, b, c] := sortedRoots (r - curve.h/(80*x)) (r - y/(80*x)) 0 | none
    some (a, b, c)

private def switch (fourth a b t : ℚ) (multiply : Tate → Point → Option Point) :
    Option (List ℚ) := do
  let k := 8*t - 5
  if k = 0 then none else
    let r := (40*t-29)/(8*k)
    let e := t + 3*r
    let baseline := (16384*t^4 + 38976*t^2 - 67280*t + 24389)/(512*k^2)
    let h := (fourth - baseline)/k
    let d := b-r
    if h = 0 ∨ e^3 = 27*h ∨ d = 0 then none else
      let (x, y) ← multiply ⟨e, h⟩ (h/d, h*(a-r)/d)
      if x = 0 then none else
        some (sortedRoots (r+y/x) (r+h/x) t)

/-- Fix sorted root two and triple, then fix sorted root three and quintuple.
The final sorted root one is omitted. The first anchor is `1/6` in the
seed `(-35267/40480, 439/10120, 1/6, 3491/5280)`. -/
private def nearUpperNodes : Option Triple := do
  let fourth : ℚ := 7569049/4608000
  let [a, b, _, t] ← switch fourth (-35267/40480) (439/10120) (1/6) Tate.triple | none
  let [left, _, middle, right] ← switch fourth a b t Tate.quintuple | none
  some (left, middle, right)

private def commonDenominator (a b c : ℚ) : ℤ × (Fin 3 → ℤ) :=
  let da : ℤ := a.den
  let db : ℤ := b.den
  let dc : ℤ := c.den
  (da * db * dc, ![a.num * db * dc, b.num * da * dc, c.num * da * db])

-- Drive and weight denominators, then the three pairs of integer numerators.
private abbrev EncodedWords := ℤ × ℤ × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)

private def encode (proposal : Option Triple) : Option EncodedWords := do
  let (left, middle, right) ← proposal
  if left < middle ∧ middle < right then
    let atoms := interpolate left middle right
    let (d, drives) := commonDenominator (atoms 0).drive (atoms 1).drive (atoms 2).drive
    let (w, weights) := commonDenominator (atoms 0).weight (atoms 1).weight (atoms 2).weight
    let row (i : Fin 3) := (drives i, weights i)
    some (d, w, row 0, row 1, row 2)
  else none

-- Elaborate the recipes to literal integer inputs. The kernel independently
-- checks those inputs with the existing checker.
private def nearLowerWords : Option EncodedWords := eval% encode nearLowerNodes
private def nearUpperWords : Option EncodedWords := eval% encode nearUpperNodes

private def integerRows (first second third : ℤ × ℤ) : Fin 3 → AtomNumerators :=
  ![⟨first.1, first.2⟩, ⟨second.1, second.2⟩, ⟨third.1, third.2⟩]

private def replay (witness : Option EncodedWords) (a : ℤ) (b : Denominator) : Bool :=
  match witness with
  | none => false
  | some (d, w, first, second, third) =>
    if positive : 0 < d ∧ 0 < w then
      let rows := integerRows first second third
      check ⟨d, positive.1⟩ ⟨w, positive.2⟩ rows a b &&
        decide (∀ i, -d < (rows i).drive ∧ (rows i).drive < d)
    else false

private theorem replay_sound {witness : Option EncodedWords} {a : ℤ} {b : Denominator}
    (ok : replay witness a b = true) :
    ∃ atoms : Fin 3 → FrozenPatchRationalHeatWitness.Atom,
      FrozenPatchRationalHeatWitness.Fits atoms (decodeHeat a b) ∧
        ∀ i, (atoms i).drive ∈ Set.Ioo (-1 : ℚ) 1 := by
  rcases witness with _ | ⟨d, w, first, second, third⟩
  · simp [replay] at ok
  · by_cases positive : 0 < d ∧ 0 < w
    · simp only [replay, dif_pos positive, Bool.and_eq_true, decide_eq_true_eq] at ok
      refine ⟨decodeAtoms ⟨d, positive.1⟩ ⟨w, positive.2⟩ (integerRows first second third),
        (check_iff _ _ _ _ _).mp ok.1, ?_⟩
      intro i
      have drivePositive : (0 : ℚ) < (d : ℚ) := by exact_mod_cast positive.1
      simpa only [Set.mem_Ioo, decodeAtoms, lt_div_iff₀ drivePositive, div_lt_iff₀ drivePositive,
        neg_mul, one_mul, ← Int.cast_neg, Int.cast_lt] using ok.2 i
    · simp [replay, positive] at ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem nearLower_checked : replay nearLowerWords 23271 ⟨10240, by decide⟩ = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem nearUpper_checked : replay nearUpperWords 25838951 ⟨9216000, by decide⟩ = true := by
  decide +kernel

theorem nearLower_fits :
    ∃ atoms : Fin 3 → FrozenPatchRationalHeatWitness.Atom,
      FrozenPatchRationalHeatWitness.Fits atoms (23271/10240) ∧
        ∀ i, (atoms i).drive ∈ Set.Ioo (-1 : ℚ) 1 :=
  replay_sound nearLower_checked

theorem nearUpper_fits :
    ∃ atoms : Fin 3 → FrozenPatchRationalHeatWitness.Atom,
      FrozenPatchRationalHeatWitness.Fits atoms (25838951/9216000) ∧
        ∀ i, (atoms i).drive ∈ Set.Ioo (-1 : ℚ) 1 :=
  replay_sound nearUpper_checked

end Max.FrozenPatchThreeDriveNearContactRegressions
