import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryValues

/-! # Relative error, with arbitrary local signs

An error bound normalized by the sum of the two squares is weaker
than one normalized by either of the summands alone. The test permits
a different sign at every point. No division by either measured
polynomial occurs, even at an exact shared zero.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryError

open HeightApolloniusJet HeightApolloniusRestriction HeightApolloniusBinaryValues
open HeightApolloniusBinary (support Bits)
open Set

set_option autoImplicit false
noncomputable section

variable {n r : ℕ} {p : Fin n → Space} {Y : Finset Space} {w : Bits n}
  {P Q : Poly} {ε u v : ℝ}

def Close (p : Fin n → Space) (w : Bits n) (P Q : Poly) (ε : ℝ) (x : Space) :=
  |(read x P)^2 - (read x Q)^2 * product p (support w) x| ≤
    ε * ((read x P)^2 + (read x Q)^2 * product p (support w) x)

def radius (p : Fin n → Space) (w : Bits n) (x : Space) :=
  ∏ i ∈ support w, dist x (p i)

def sign (p : Fin n → Space) (w : Bits n) (σ : Y → Bool) (i : Y) :=
  if σ i then radius p w i else -radius p w i

theorem square (p : Fin n → Space) (w : Bits n) (σ : Y → Bool) : Square p w (sign p w σ) := by
  intro i
  simp only [sign,radius,product]
  split <;> simp [Finset.prod_pow]

theorem scalar (ep : 0 ≤ ε) (fit : |u^2-v^2| ≤ ε*(u^2+v^2)) (align : 0 ≤ u*v) :
    |u-v| ≤ ε*|u+v| := by
  by_cases zero : u+v = 0
  · have s : (u-v)^2 = 0 := by nlinarith [sq_nonneg (u-v)]
    rw [sq_eq_zero_iff.mp s,abs_zero]
    exact mul_nonneg ep (abs_nonneg _)
  apply le_of_mul_le_mul_right _ (abs_pos.mpr zero)
  rw [← abs_mul,show (u-v)*(u+v) = u^2-v^2 by ring,mul_assoc,← sq,sq_abs]
  exact fit.trans (mul_le_mul_of_nonneg_left (by nlinarith) ep)

theorem align (a : P.totalDegree ≤ r) (c : Q.totalDegree ≤ r) (ep : 0 ≤ ε)
    (fit : ∀ x ∈ Y, Close p w P Q ε x) :
    ∃ σ : Y → Bool, ∀ i, |pair r (sign p w σ) (obs Y a,obs Y c) i| ≤
      ε * |pair r (-(sign p w σ)) (obs Y a,obs Y c) i| := by
  let σ := fun i : Y => decide (0 ≤ read i P * (radius p w i * read i Q))
  refine ⟨σ,fun i => ?_⟩
  change |read i P - sign p w σ i * read i Q| ≤ ε * |read i P - (-sign p w σ i) * read i Q|
  rw [neg_mul,sub_neg_eq_add]
  apply scalar ep
  · rw [mul_pow,square p w σ i,mul_comm (product p _ _)]
    exact fit i i.property
  simp only [sign,σ,decide_eq_true_eq]
  split
  · assumption
  rename_i no
  rw [neg_mul,mul_neg,neg_nonneg]
  exact le_of_not_ge no

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryError
