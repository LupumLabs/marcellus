import Mhd.Generated.AxialHelicity
import Mhd.Helicity.SimplicialHelicityAndExtrusion

/-! Exact periodic axial projection and Whitney helicity. -/

namespace Mhd.Axial

open Aeneas.Std Result
open Mhd.Generated.AxialHelicity
open Mhd.SimplicialHelicityAndExtrusion (whitney3)

set_option autoImplicit false

def integer : Mhd.Generated.AxialHelicity.Ring ℤ where
  plus x y := ok (x + y)
  minus x y := ok (x - y)
  times x y := ok (x * y)

theorem fluctuation_spec (n p t : ℤ) :
    fluctuation integer n p t = ok (n * p - t) := by
  simp only [fluctuation, integer, bind_tc_ok]

theorem mean_difference (n m : ℕ) (p t : ℤ) (hn : 0 < n) (hm : 0 < m) :
    ((↑((n : ℤ) * p - t) : ℚ) / (n * m)) = (p : ℚ) / m - t / (n * m) := by
  push_cast
  field_simp

theorem guide_invariant (n p t g : ℤ) :
    fluctuation integer n (p + g) (t + n * g) = fluctuation integer n p t := by
  rw [fluctuation_spec, fluctuation_spec, mul_add, add_sub_add_right_eq_sub]

abbrev Pair := ℤ × ℤ

def total (l : List Pair) : Pair := ((l.map Prod.fst).sum, (l.map Prod.snd).sum)

def center (l : List Pair) : List Pair :=
  l.map fun p => (l.length * p.1 - (total l).1, l.length * p.2 - (total l).2)

private theorem sumFluctuations (l : List Pair) (f : Pair → ℤ) (n t : ℤ) :
    (l.map fun p => n * f p - t).sum = n * (l.map f).sum - l.length * t := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
    ring

theorem centered (l : List Pair) : total (center l) = (0, 0) := by
  simp only [total, center, List.map_map, Function.comp_def, sumFluctuations, sub_self]

/-- Six oriented Kuhn tetrahedra. The lower and upper transverse
    edge pairs are (a,b) and (c,d). Every edge is scaled by six. -/
def cube (a b c d : ℤ) : ℤ :=
  let x := 3 * (a + c)
  let y := 3 * (b + d)
  let z := x + y
  whitney3 ![6*a, 6*(a+b), z, 6*b, y, 0] -
  whitney3 ![6*a, x, z, 0, y, 6*d] -
  whitney3 ![6*b, 6*(a+b), z, 6*a, x, 0] +
  whitney3 ![6*b, y, z, 0, x, 6*c] +
  whitney3 ![0, x, z, 6*c, 6*(c+d), 6*d] -
  whitney3 ![0, y, z, 6*d, 6*(c+d), 6*c]

theorem kuhn_cube (a b x y : ℤ) :
    cube a b (a + y) (b - x) = 108 * (a * x + b * y) := by
  simp [cube, whitney3]
  ring

theorem accumulate_spec (a b h x y : ℤ) :
    accumulate integer a b h x y = ok (a + y, b - x, h + (a * x + b * y)) := by
  simp only [accumulate, integer, bind_tc_ok]

/-- Iterate the extracted update once per layer in axial order. -/
def scan (a b h : ℤ) : List Pair → Result (ℤ × ℤ × ℤ)
  | [] => ok (a, b, h)
  | (x, y) :: l => do
    let (c, d, s) ← accumulate integer a b h x y
    scan c d s l

def pairing (a b : ℤ) : List Pair → ℤ
  | [] => 0
  | (x, y) :: l => a * x + b * y + pairing (a + y) (b - x) l

def whitney (a b : ℤ) : List Pair → ℤ
  | [] => 0
  | (x, y) :: l => cube a b (a + y) (b - x) + whitney (a + y) (b - x) l

theorem scan_spec (l : List Pair) (a b h : ℤ) :
    scan a b h l = ok (a + (total l).2, b - (total l).1, h + pairing a b l) ∧
    whitney a b l = 108 * pairing a b l := by
  induction l generalizing a b h with
  | nil => simp [total, scan, pairing, whitney]
  | cons p l ih =>
    obtain ⟨x, y⟩ := p
    obtain ⟨hs, hw⟩ := ih (a + y) (b - x) (h + (a * x + b * y))
    constructor
    · simp only [scan, accumulate_spec, bind_tc_ok]
      change scan (a + y) (b - x) (h + (a * x + b * y)) l = _
      rw [hs]
      simp only [total, List.map_cons, List.sum_cons, pairing, Result.ok.injEq, Prod.mk.injEq]
      exact ⟨by ring, by ring, by ring⟩
    · rw [whitney, kuhn_cube, hw, pairing]
      ring

theorem shift (l : List Pair) (a b u v : ℤ) :
    pairing (a + u) (b + v) l =
      pairing a b l + u * (total l).1 + v * (total l).2 := by
  induction l generalizing a b with
  | nil => simp [pairing, total]
  | cons p l ih =>
    obtain ⟨x, y⟩ := p
    simp only [pairing, add_right_comm a u y, show b + v - x = b - x + v by ring,
      ih, total, List.map_cons, List.sum_cons]
    ring

def project (n : ℤ) (t : Pair) : List Pair → Result (List Pair)
  | [] => ok []
  | (x, y) :: l => do
    let fx ← fluctuation integer n x t.1
    let fy ← fluctuation integer n y t.2
    let tail ← project n t l
    ok ((fx, fy) :: tail)

private theorem project_eq (l : List Pair) (n : ℤ) (t : Pair) :
    project n t l = ok (l.map fun p => (n * p.1 - t.1, n * p.2 - t.2)) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨x, y⟩ := p
    simp only [project, fluctuation_spec, ih, bind_tc_ok, List.map_cons]

/-- Mathematical composition of the two extracted operations. -/
def measure (l : List Pair) : Result (ℤ × ℤ × ℤ) := do
  let f ← project l.length (total l) l
  scan 0 0 0 f

/-- A periodic potential exists and its two free constants cancel. -/
theorem projected_helicity (l : List Pair) (u v : ℤ) :
    measure l = ok (0, 0, pairing 0 0 (center l)) ∧
    whitney u v (center l) = 108 * pairing 0 0 (center l) := by
  have hs := shift (center l) 0 0 u v
  simp only [centered, zero_add, mul_zero, add_zero] at hs
  have hp : measure l = scan 0 0 0 (center l) := by
    simp only [measure, project_eq, bind_tc_ok, center]
  rw [hp, (scan_spec _ 0 0 0).1, (scan_spec _ u v 0).2, hs, centered]
  simp

/-- m identical cubes per layer and a common flux denominator n*m. -/
theorem physical_scale (n m : ℕ) (h unit : ℚ) (hn : 0 < n) (hm : 0 < m) :
    m * h * (unit / (n * m)) ^ 2 = h * unit ^ 2 / ((n * m) * n) := by
  field_simp

end Mhd.Axial
