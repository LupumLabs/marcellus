import Max.Hypotheses.PolyMax.Height.Quadratic.Dependence
import Max.Hypotheses.PolyMax.Height.Open

/-! # Sampling with the interpolated determinant -/

namespace Max.Hypotheses.PolyMax.Height.Quadratic

open Filter Topology Sampling

set_option autoImplicit false

/-- A bound on the bit size of the relation for the value and gradient. -/
def cost (m d b : ℕ) := (b+d+3) * width m d ^ 2

def denominator (m d b : ℕ) := mesh m d b (cost m d b)

theorem denominator_pos (m d b : ℕ) : 0 < denominator m d b := Nat.succ_pos _

/-- Comparison with the earlier sampling grid at the same degree and weight. -/
theorem denominator_le_grid (m d b : ℕ) : denominator m d b ≤ gridSize m d b := by
  have le : width m d ≤ radius (m+1) d := by
    unfold width radius
    exact (Nat.pow_le_pow_left (by omega : (m+1)*d+1 ≤ (m+1)*d+2) _).trans
      (Nat.pow_le_pow_right (by omega) (by nlinarith))
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul (by omega : b+d+3 ≤ b+d+8) (Nat.pow_le_pow_left le 2)))) 1

variable {ι : Type} [Fintype ι] {P : Poly ι} {d b : ℕ} {U : (ι → ℝ) → Prop}

theorem relation (deg : P.totalDegree ≤ d) (size : weight P ≤ 2^b) :
    Peak.Relation P (cost (Fintype.card ι) d b) :=
  dependence (Peak.family_degree deg) (Peak.family_weight deg size)

theorem sample (ne : P ≠ 0)
    (deg : P.totalDegree + 2 * Fintype.card ι ≤ d)
    (size : weight P * 2 ^ Fintype.card ι ≤ 2^b)
    (stable : ∀ z, value P z ≠ 0 → ∀ᶠ w in 𝓝 z, U w ↔ U z)
    {x : ι → ℝ} (inside : ‖x‖ < 1) (good : ∀ᶠ z in 𝓝 x, U z) :
    let N := denominator (Fintype.card ι) d b
    ∃ p : ι → ℤ, (∀ i, (p i).natAbs ≤ N) ∧ ‖grid p N‖ < 1 ∧
      value P (grid p N) ≠ 0 ∧ U (grid p N) :=
  sample_open_of_relation (fun _ h g => relation h g) ne deg size stable inside good

end Max.Hypotheses.PolyMax.Height.Quadratic
