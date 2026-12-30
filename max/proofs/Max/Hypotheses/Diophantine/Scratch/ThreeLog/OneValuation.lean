import Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneProject
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.OnePadic

/-! # The integral two-logarithm determinant at high valuation

Clear the pivot and both rational denominators only after the integral
principal powers have been used. The required divisibility survives the
entire row multiplication. The resulting matrix is exactly the integer
matrix selected by the asymmetric zero estimate.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneValuation

open scoped Padic
open OneZero OneGrid OneUnit OneProject Max.Arithmetic.PadicInterpolationDeterminant

set_option autoImplicit false
noncomputable section

variable {p s K L q : ℕ} [Fact p.Prime] {α β : ℚ} {a d u : ℤ_[p]} {b : Pair}

def scale (b : Pair) (α β : ℚ) (Q : ℕ) (r : Row K L) : ℤ :=
  OneClear.factor α β Q r.1.val * b.2 ^ r.2.val

theorem evaluated (hs : 0 < s) (ha : Lift s α a) (hd : Lift s β d)
    (hu : (b.2 : ℤ_[p]) * u = 1) (r : Row K L) (j : Box L q) :
    (OneClear.integerEntry b α β (q + L) r (index j) : ℤ_[p]) =
    (scale b α β (q + L) r : ℤ_[p]) *
      (x u b (index j) ^ r.2.val * ordinate hs a d (index j) r.1.val) := by
  have h := congrArg (fun v : ℚ => (v : ℚ_[p])) (OneClear.entry_cast b α β r j)
  have e := congrArg (fun v : ℤ_[p] => (v : ℚ_[p])) (coord_cast hu (index j))
  simp only [PadicInt.coe_intCast, PadicInt.coe_mul] at e
  apply Subtype.ext
  simp only [entry, column, project, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast] at h
  simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_intCast, ordinate_cast hs ha hd,
    Rat.cast_mul, Rat.cast_pow, scale, Int.cast_mul, Int.cast_pow]
  rw [h, e, mul_pow]
  ring

def error (hs : 0 < s) (a d u : ℤ_[p]) (b : Pair) (r : Row K L) (j : Index) : ℤ_[p] :=
  x u b j ^ r.2.val * (ordinate hs a d j r.1.val - principalPower hs a (r.1.val * x u b j))

theorem padic (hs : 0 < s) (ha : Lift s α a) (hd : Lift s β d)
    (hu : (b.2 : ℤ_[p]) * u = 1) (hne : form b α β ≠ 1)
    (hv : ((s * (K * L - 1) : ℕ) : ℤ) ≤ padicValRat p (form b α β - 1))
    (e : Selection K L q) :
    (p : ℤ_[p]) ^ (s * OnePadic.gain K L) ∣ ((OneClear.matrix b α β e).det : ℤ_[p]) := by
  let X := fun j => x u b (index (e j))
  let E := Matrix.of fun r j : Row K L => error hs a d u b r (index (e j))
  let A := Matrix.of fun r j : Row K L =>
    X j ^ r.2.val * principalPower hs a (r.1.val * X j) + E r j
  let v := fun r : Row K L => (scale b α β (q + L) r : ℤ_[p])
  have h : ∀ r j, (p : ℤ_[p]) ^ (s * (K * L - 1)) ∣ E r j := by
    intro r j
    exact dvd_mul_of_dvd_right (OneProject.error hs ha hd hu hne hv _ _) _
  have eq : (Int.castRingHom ℤ_[p]).mapMatrix (OneClear.matrix b α β e) =
      Matrix.of (fun r j => v r * A r j) := by
    ext r j
    change (OneClear.integerEntry b α β (q + L) r (index (e j)) : ℤ_[p]) = v r * A r j
    simp only [A, E, X, error, Matrix.of_apply, mul_sub, add_sub_cancel]
    exact evaluated hs ha hd hu r (e j)
  change _ ∣ (Int.castRingHom ℤ_[p]) (OneClear.matrix b α β e).det
  rw [RingHom.map_det, eq, Matrix.det_mul_column]
  exact dvd_mul_of_dvd_right (OnePadic.full hs a X E h) _

/-- The lower bound for every integral determinant of the prescribed shape. -/
theorem integer (hs : 0 < s) (hα : Principal p s α) (hβ : Principal p s β)
    (hb : ¬(p : ℤ) ∣ b.2) (hne : form b α β ≠ 1)
    (hv : ((s * (K * L - 1) : ℕ) : ℤ) ≤ padicValRat p (form b α β - 1))
    (e : Selection K L q) :
    (p : ℤ) ^ (s * OnePadic.gain K L) ∣ (OneClear.matrix b α β e).det := by
  obtain ⟨a, ha⟩ := hα
  obtain ⟨d, hd⟩ := hβ
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp (Power.pivot hb)
  rw [← PadicInt.pow_p_dvd_int_iff]
  exact padic hs ha hd hu hne hv e

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneValuation
