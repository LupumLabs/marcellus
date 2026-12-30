import Max.Hypotheses.PolyMax.Offplane.Split.Chart

/-! # Constructing rational input for two observations

Prescribe positive half-angle parameters a,b at the observations
(0,0) and (1,0). The slopes x/y and (x−1)/y are (t−1/t)/2 for
t = a,b respectively. The two distances are then rational.

We also provide a row operation to generate candidate weights. The
certificate checks all final moments afresh. It does not require that
the pivots be nonzero or the linear equations have a unique solution.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Split.Recipe

open Chart

set_option autoImplicit false

def site (t : Point) : Point :=
  let (a,b) := t
  let d := (a-b)*(1+a*b)
  ((a^2-1)*b/d, 2*a*b/d)

def left (t : Point) : ℚ :=
  let (a,b) := t
  (1+a^2)*b / |(a-b)*(1+a*b)|

def right (t : Point) : ℚ :=
  let (a,b) := t
  (1+b^2)*a / |(a-b)*(1+a*b)|

theorem distances {a b : ℚ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    0 < left (a,b) ∧ 0 < right (a,b) ∧
    squared (site (a,b)) (0,0) = left (a,b) ^ 2 ∧
    squared (site (a,b)) (1,0) = right (a,b) ^ 2 := by
  have hd := sub_ne_zero.mpr hne
  have hp : 0 < 1 + a*b := by positivity
  simp only [site, squared, left, right, div_pow, sq_abs, sub_zero]
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · field_simp
    ring
  field_simp
  ring

abbrev Table (n : ℕ) := Fin n → Fin (n+1) → ℚ

/-- Normalize a pivot row and clear its column in the other rows. -/
def step {n : ℕ} (A : Table n) (i : Fin n) : Table n :=
  let line (j) := A i j / A i i.castSucc
  fun k j => if k = i then line j else A k j - A k i.castSucc * line j

end Max.Hypotheses.PolyMax.Offplane.Split.Recipe
