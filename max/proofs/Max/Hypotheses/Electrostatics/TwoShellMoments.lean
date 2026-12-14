import Max.Hypotheses.Electrostatics.TwoShellSites
import Mathlib.Tactic.LinearCombination

/-! # A dual Laplacian certificate through degree seven

The quadrature error on a polynomial is a linear combination of coefficients
of its Laplacian. The combining functional uses just the constant and the
pure powers of degrees two and four. Sign symmetry removes any monomial
with an odd exponent, and permutations leave seven even exponent patterns.
-/

namespace Max.Hypotheses.Electrostatics.TwoShell

set_option autoImplicit false
noncomputable section

def error (α t : ℝ) : Poly →ₗ[ℝ] ℝ :=
  (∑ i, weight α i • eval (node t i)) - eval 0

theorem reproduces_iff (α t : ℝ) (n : ℕ) :
    Reproduces (node t) (weight α) n ↔
      ∀ f : Poly, DegreeLE f n → laplacian f = 0 → error α t f = 0 := by
  simp [Reproduces, error, LinearMap.sum_apply, sub_eq_zero]

/-- Average of the two signed powers, also valid at `k = 0`. -/
def signedPower (u : ℝ) (k : ℕ) : ℝ := (u ^ k + (-u) ^ k) / 2

/-- The error on a single monomial, using the common coordinate scale `u`. -/
def moment (α u : ℝ) (a b c : ℕ) : ℝ :=
  α / 3 * (signedPower 1 a * 0 ^ b * 0 ^ c + 0 ^ a * signedPower 1 b * 0 ^ c +
    0 ^ a * 0 ^ b * signedPower 1 c) +
  (1 - α) / 3 * (0 ^ a * signedPower u b * signedPower u c +
    signedPower u a * 0 ^ b * signedPower u c + signedPower u a * signedPower u b * 0 ^ c) -
  0 ^ a * 0 ^ b * 0 ^ c

theorem error_X (α t : ℝ) (a b c : ℕ) : error α t (X a b c) = moment α (scale t) a b c := by
  simp [error, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fin.sum_univ_three, weight, eval_X, monomial, node, signed,
    moment, signedPower]
  ring

private def coeff (α u : ℝ) (a b c : ℕ) : ℝ :=
  if a % 2 + b % 2 + c % 2 = 0 ∧ (a * b + a * c + b * c = 0) then
    match a + b + c with
    | 0 => (α + 2 * (1 - α) * u ^ 2) / 6
    | 2 => (α + 2 * (1 - α) * u ^ 4) / 36
    | 4 => (α + 2 * (1 - α) * u ^ 6) / 90
    | _ => 0
  else 0

private def residual (α u : ℝ) (a b c : ℕ) : ℝ :=
  moment α u a b c - (second a * coeff α u (a - 2) b c +
    second b * coeff α u a (b - 2) c + second c * coeff α u a b (c - 2))

private theorem swap₁ (α u : ℝ) (a b c : ℕ) :
    residual α u a b c = residual α u b a c := by
  have eq (x y z : ℕ) : coeff α u x y z = coeff α u y x z := by
    unfold coeff
    rw [add_comm (x % 2) (y % 2), add_comm x y,
      show x * y + x * z + y * z = y * x + y * z + x * z by ring]
  unfold residual moment
  rw [eq (a - 2) b c, eq a (b - 2) c, eq a b (c - 2)]
  ring

private theorem swap₂ (α u : ℝ) (a b c : ℕ) :
    residual α u a b c = residual α u a c b := by
  have eq (x y z : ℕ) : coeff α u x y z = coeff α u x z y := by
    unfold coeff
    rw [add_right_comm (x % 2) (y % 2) (z % 2), add_right_comm x y z,
      show x * y + x * z + y * z = x * z + x * y + z * y by ring]
  unfold residual moment
  rw [eq (a - 2) b c, eq a (b - 2) c, eq a b (c - 2)]
  ring

private theorem odd_zero (α u : ℝ) (a b c : ℕ) (ha : a % 2 = 1) :
    residual α u a b c = 0 := by
  have hz (v : ℝ) : signedPower v a = 0 := by
    simp [signedPower, (Nat.odd_iff.mpr ha).neg_pow]
  have hc (x y z : ℕ) (hx : x % 2 = 1) : coeff α u x y z = 0 := by
    unfold coeff
    rw [if_neg (by omega)]
  have hd : second a * coeff α u (a - 2) b c = 0 := by
    by_cases h : a = 1
    · simp [h, second]
    · rw [hc _ _ _ (by omega), mul_zero]
  simp [residual, moment, hz, zero_pow (show a ≠ 0 by omega), hd, hc _ _ _ ha]

private theorem ordered_zero {α u : ℝ} {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hn : a + b + c ≤ 7)
    (h4 : 4 ≤ a + b + c → α = (1 - α) * u ^ 4)
    (h6 : 6 ≤ a + b + c → α = 13 * (1 - α) * u ^ 6) :
    residual α u a b c = 0 := by
  by_cases ha : a % 2 = 1
  · exact odd_zero _ _ _ _ _ ha
  by_cases hb : b % 2 = 1
  · rw [swap₁, odd_zero _ _ _ _ _ hb]
  by_cases hc : c % 2 = 1
  · rw [swap₂, swap₁, odd_zero _ _ _ _ _ hc]
  rcases (show a = 0 ∨ a = 2 by omega) with rfl | rfl
  · rcases (show b = 0 ∨ b = 2 by omega) with rfl | rfl
    · rcases (show c = 0 ∨ c = 2 ∨ c = 4 ∨ c = 6 by omega) with rfl | rfl | rfl | rfl <;>
        norm_num [residual, moment, signedPower, coeff, second] <;> ring
    · rcases (show c = 2 ∨ c = 4 by omega) with rfl | rfl <;>
        norm_num [residual, moment, signedPower, coeff, second]
      · linear_combination -1/9 * h4 (by decide)
      · linear_combination -1/45 * h6 (by decide)
  · obtain rfl : b = 2 := by omega
    obtain rfl : c = 2 := by omega
    norm_num [residual, moment, signedPower, coeff, second]

private theorem residual_zero {α u : ℝ} {n : ℕ} (hn : n ≤ 7)
    (h4 : 4 ≤ n → α = (1 - α) * u ^ 4)
    (h6 : 6 ≤ n → α = 13 * (1 - α) * u ^ 6)
    (a b c : ℕ) (h : a + b + c ≤ n) : residual α u a b c = 0 := by
  have sorted (x y z : ℕ) (hxy : x ≤ y) (hyz : y ≤ z) (hs : x + y + z ≤ n) :
      residual α u x y z = 0 :=
    ordered_zero hxy hyz (hs.trans hn) (fun h => h4 (h.trans hs)) (fun h => h6 (h.trans hs))
  have pair (x y z : ℕ) (hxy : x ≤ y) (hs : x + y + z ≤ n) :
      residual α u x y z = 0 := by
    rcases le_total y z with hyz | hzy
    · exact sorted x y z hxy hyz hs
    rw [swap₂]
    rcases le_total x z with hxz | hzx
    · exact sorted x z y hxz hzy (by omega)
    rw [swap₁]
    exact sorted z x y hzx hxy (by omega)
  rcases le_total a b with hab | hba
  · exact pair a b c hab h
  rw [swap₁]
  exact pair b a c hba (by omega)

/-- Under the two scalar moment conditions the error factors through the
formal Laplacian, even for inhomogeneous tests. -/
theorem factors {α t : ℝ} {n : ℕ} (ht : 0 ≤ t) (hn : n ≤ 7)
    (h4 : 4 ≤ n → 4 * α = (1 - α) * t ^ 2)
    (h6 : 6 ≤ n → 8 * α = 13 * (1 - α) * t ^ 3) :
    ∃ L : Poly →ₗ[ℝ] ℝ, ∀ f : Poly, DegreeLE f n → error α t f = L (laplacian f) := by
  have hu4 (h : 4 ≤ n) : α = (1 - α) * scale t ^ 4 := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, scale_sq ht]
    linear_combination h4 h / 4
  have hu6 (h : 6 ≤ n) : α = 13 * (1 - α) * scale t ^ 6 := by
    rw [show 6 = 2 * 3 by rfl, pow_mul, scale_sq ht]
    linear_combination h6 h / 8
  let L := Finsupp.linearCombination ℝ (fun e : Exponent => coeff α (scale t) e.1 e.2.1 e.2.2)
  refine ⟨L, fun f hf => ?_⟩
  have expand : f = ∑ e ∈ f.support, f e • X e.1 e.2.1 e.2.2 := by
    simpa [X, Finsupp.sum] using (Finsupp.sum_single f).symm
  rw [expand, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun ⟨a, b, c⟩ he => ?_
  rw [map_smul, map_smul, map_smul, error_X, laplacian_X]
  congr 1
  have eq := sub_eq_zero.mp (residual_zero hn hu4 hu6 a b c (hf _ he))
  simpa [laplaceMono, map_add, map_smul, L, X] using eq

theorem reproduces_of_moments {α t : ℝ} {n : ℕ} (ht : 0 ≤ t) (hn : n ≤ 7)
    (h4 : 4 ≤ n → 4 * α = (1 - α) * t ^ 2)
    (h6 : 6 ≤ n → 8 * α = 13 * (1 - α) * t ^ 3) :
    Reproduces (node t) (weight α) n := by
  obtain ⟨L, hL⟩ := factors ht hn h4 h6
  rw [reproduces_iff]
  intro f hf hl
  rw [hL f hf, hl, map_zero]

end
end Max.Hypotheses.Electrostatics.TwoShell
