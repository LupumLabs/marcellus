import Navier.HomPolyCapture.Meaning.StrictRatio
import Navier.Analysis.ShearColumnReachablePrice

/-! # Two finite budgets for the exterior correction

Both plans allow unit velocity weight. The second permits the
scalar weight of the terminal sensor pair. No feasible storage
or domain cover is supplied by the arithmetic.
-/

namespace Navier.HomPolyCapture.Meaning.ShearReachable

open Navier.Shear.Nonlinear Column Reachable

set_option autoImplicit false

def radius (i : Fin 2) : ℕ := if i = 0 then 92 else 139
def hundredths (i : Fin 2) : ℕ := if i = 0 then 100 else 283

def row (r n : ℕ) : StrictRatio :=
  ⟨722500 + 17579*n, 100000*(r^2+1-100), 2973, 1000000⟩

/-- Each plan uses the first integer radius passing this strict
budget. The adjacent rejection concerns this estimate only. -/
theorem boundary (i : Fin 2) :
    let a := row (radius i) (hundredths i)
    let b := row (radius i - 1) (hundredths i)
    a.Fits ∧ a.Accepted ∧ b.Fits ∧ ¬ b.Accepted := by
  intro a b
  have fits : ∀ j, (row (radius j) (hundredths j)).Fits ∧
      (row (radius j - 1) (hundredths j)).Fits := by
    unfold StrictRatio.Fits
    decide +kernel
  refine ⟨(fits i).1,(a.accepted_iff (fits i).1).mpr ?_,(fits i).2,?_⟩
  · unfold a
    fin_cases i <;> decide
  rw [b.accepted_iff (fits i).2]
  unfold b
  fin_cases i <;> decide

theorem supports (i : Fin 2) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {c : Response H} {T : ℝ} (diagonal : DiagonalPath c T) (peak : LinearPeak T)
    (cover : 0.723 < c.roll → c.spend < 14.45 →
      Nonempty (Test c T ((radius i:ℝ)^2+1) 1 (hundredths i / 100))) :
    c.Supports 1.68 0.192 := by
  apply Reachable.supports diagonal peak zero_le_one _ cover
  let a := row (radius i) (hundredths i)
  have h := (a.bound (boundary i).1 (boundary i).2.1 (by norm_num [a,row])
    (e := (a.num:ℝ)/a.den) rfl).le
  have eq : (a.num:ℝ)/a.den =
      (7.225*1+17.579*((hundredths i:ℝ)/100)) / ((radius i:ℝ)^2+1-100) := by
    unfold a
    fin_cases i <;> norm_num [row,radius,hundredths]
  rw [eq] at h
  exact h.trans (by norm_num [a,row])

end Navier.HomPolyCapture.Meaning.ShearReachable

/-- info: 'Navier.HomPolyCapture.Meaning.ShearReachable.boundary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearReachable.boundary

/-- info: 'Navier.HomPolyCapture.Meaning.ShearReachable.supports' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearReachable.supports
