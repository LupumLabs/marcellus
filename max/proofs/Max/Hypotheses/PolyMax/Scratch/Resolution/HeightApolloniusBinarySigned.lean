import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryFloor

/-! # Two polynomial columns per monomial

One row uses the actual positive product of distances with one
independently chosen sign. Squaring eliminates exactly that choice.
All tests below remain valid at coincident observations and sites.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinarySigned

open HeightApolloniusDimension HeightApolloniusRestriction HeightApolloniusBinaryError
open HeightApolloniusBinary (Bits support)
open Module

set_option autoImplicit false
noncomputable section

abbrev Pair (r : ℕ) := Low r × Low r

def width (r : ℕ) := finrank ℝ (Pair r)

theorem cubic (r : ℕ) : 3 * width r = (r+1)*(r+2)*(r+3) := by
  rw [width,finrank_prod,← dimension r]
  omega

theorem positive (r : ℕ) : 0 < width r := by
  have h : 0 < (r+1)*(r+2)*(r+3) := by positivity
  rw [← cubic] at h
  omega

variable {α : Type} {n r : ℕ} {p : Fin n → Space} {w : Bits n} {x : Space}
  {A : Pair r} {σ : Bool}

def factor (p : Fin n → Space) (w : Bits n) (σ : Bool) (x : Space) :=
  if σ then radius p w x else -radius p w x

def row (r : ℕ) (p : Fin n → Space) (w : Bits n) (σ : Bool) (x : Space) :
    Pair r →ₗ[ℝ] ℝ where
  toFun A := read x A.1.val - factor p w σ x * read x A.2.val
  map_add' A B := by simp; ring
  map_smul' a A := by simp [MvPolynomial.smul_eq_C_mul,HeightApolloniusRestriction.read]; ring

def grid (r : ℕ) (p : Fin n → Space) (w : Bits n) (σ : α → Bool) (x : α → Space) :=
  LinearMap.pi fun i => row r p w (σ i) (x i)

theorem sq (p : Fin n → Space) (w : Bits n) (σ : Bool) (x : Space) :
    factor p w σ x ^ 2 = product p (support w) x := by
  simp only [factor,radius,product]
  split <;> simp [Finset.prod_pow]

theorem clear (zero : row r p w σ x A = 0) :
    (read x A.1.val)^2 = (read x A.2.val)^2 * product p (support w) x := by
  have e : read x A.1.val = factor p w σ x * read x A.2.val := sub_eq_zero.mp zero
  rw [e,mul_pow,sq,mul_comm]

theorem signs (eq : (read x A.1.val)^2 = (read x A.2.val)^2 * product p (support w) x) :
    ∃ s : Bool, row r p w s x A = 0 := by
  have h : (read x A.1.val)^2 = (factor p w true x * read x A.2.val)^2 := by
    rw [mul_pow,sq,mul_comm,eq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e
  · exact ⟨true,sub_eq_zero.mpr e⟩
  refine ⟨false,?_⟩
  change read x A.1.val - factor p w false x * read x A.2.val = 0
  rw [e]
  simp [factor]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinarySigned
