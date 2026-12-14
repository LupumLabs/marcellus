import Navier.Semantics.UnitSign.WeightedObstruction.Cubic

/-! One square per group for a translate of the obstruction cubic: reduction to a plane curve.

`OneSquare l`: the group sums to one weighted square `a f^2`, `a ≥ 0` (zero-weight entries,
repeated or proportional squares are free). For a list with nonnegative weights, as `Valid`
requires, it follows from the landed `Weighted.OneActive` (`oneSquare_of_oneActive`).

For `d ≠ 0, 6` every valid certificate of `cubic d` has `α = β = 0` and a constant square `s`
(`shape`: nonzero end values, squarefree), so with `λ = K / s^2 > 0` it reads
`λ cubic d = E + X ∑ C F² + (1 - X) ∑ D G²`, every square of degree `≤ 1` (`flat_identity`).
When each group is one weighted square, `∑ C F² = a F^2` and `∑ D G² = b G^2` with
`deg F, deg G ≤ 1` (`OneSquare.linear`). Comparing coefficients of
`λ cubic d = E + X a F^2 + (1 - X) b G^2` (`coeff_reduction`), with `V = b g₁^2 / (32 λ)` the
share of the second leading square:

* `V = 0` forces `E = λ (d - 8)`;
* `V > 0` gives a rational point `(V, y)`, `y = -g₀ / g₁`, of the plane curve
  `4 V y^2 + 4 V (V - 1/2) y = V^2 - V/4 + 1` (`Curve`) with `E = λ (d - 32 V y^2)`.

The curve does not depend on `d`. -/

namespace Navier.Semantics.UnitSign

open Polynomial Weighted

set_option autoImplicit false

noncomputable section

namespace WeightedObstruction

/-- The group sums to one weighted square. -/
def OneSquare (l : List (ℚ × ℚ[X])) : Prop :=
  ∃ a : ℚ, ∃ f : ℚ[X], 0 ≤ a ∧ sumSq l = C a * f ^ 2

/-- In a list with nonnegative weights, at most one square of positive weight (the landed
`OneActive`) is one weighted square. -/
theorem oneSquare_of_oneActive {l : List (ℚ × ℚ[X])} (hl : Weights l) (h : OneActive l) :
    OneSquare l := by
  obtain ⟨a, f, ha, hs, -⟩ := single_of_oneActive hl h
  exact ⟨a, f, ha, hs⟩

theorem natDegree_sumSq_le {l : List (ℚ × ℚ[X])} {m : ℕ} (h : ∀ e ∈ l, e.2.natDegree ≤ m) :
    (sumSq l).natDegree ≤ 2 * m := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [sumSq_cons]
    refine (natDegree_add_le _ _).trans
      (max_le ?_ (ih fun e' h' => h e' (List.mem_cons_of_mem _ h')))
    refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_)
    have := h e List.mem_cons_self
    omega

/-- Under caps `≤ 1`, one weighted square has a square of degree `≤ 1`. -/
theorem OneSquare.linear {l : List (ℚ × ℚ[X])} (hd : ∀ e ∈ l, e.2.natDegree ≤ 1)
    (h : OneSquare l) : ∃ a : ℚ, ∃ f : ℚ[X], 0 ≤ a ∧ f.natDegree ≤ 1 ∧ sumSq l = C a * f ^ 2 := by
  obtain ⟨a, f, ha, hs⟩ := h
  rcases ha.eq_or_lt with rfl | hpos
  · exact ⟨0, 0, le_rfl, by simp, by rw [hs]; simp⟩
  · refine ⟨a, f, ha, ?_, hs⟩
    have h2 := natDegree_sumSq_le hd
    rw [hs, natDegree_C_mul hpos.ne', natDegree_pow] at h2
    omega

/-- For `d ≠ 0, 6` a valid certificate of `cubic d` has no endpoint powers and a constant
square. -/
theorem shape {d : ℚ} (hd0 : d ≠ 0) (hd6 : d ≠ 6) {c : WeightedCertificate}
    (hc : c.Valid (cubic d)) : c.alpha = 0 ∧ c.beta = 0 ∧ c.square.natDegree = 0 := by
  have hid := hc.identity
  have hK := hc.scale_pos
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    have h0 := congrArg (eval 0) hid
    simp only [eval_mul, eval_C, cubic_eval, eval_pow, eval_X, zero_pow h, zero_mul] at h0
    rcases mul_eq_zero.mp (by linarith : c.scale * d = 0) with h1 | h1
    · exact hK.ne' h1
    · exact hd0 (by linarith)
  · by_contra h
    have h1 := congrArg (eval 1) hid
    simp only [eval_mul, eval_C, cubic_eval, eval_pow, eval_X, eval_sub, eval_one, sub_self,
      zero_pow h, mul_zero, zero_mul] at h1
    rcases mul_eq_zero.mp (by linarith : c.scale * (d - 6) = 0) with h2 | h2
    · exact hK.ne' h2
    · exact hd6 (by linarith)
  · have hdvd : c.square * c.square ∣ C c.scale * cubic d :=
      ⟨X ^ c.alpha * (1 - X) ^ c.beta * c.core (cubic d), by rw [hid]; ring⟩
    have hu : IsUnit (C c.scale) := isUnit_C.mpr (IsUnit.mk0 _ hK.ne')
    exact natDegree_eq_zero_of_isUnit (squarefree_cubic d _ (hu.dvd_mul_left.mp hdvd))

/-- For `d ≠ 0, 6` a valid certificate reads `λ cubic d = E + X ∑ C F² + (1 - X) ∑ D G²` with
`λ = K / s^2 > 0`, `s` the constant square, and every square of degree `≤ 1`. -/
theorem flat_identity {d : ℚ} (hd0 : d ≠ 0) (hd6 : d ≠ 6) {c : WeightedCertificate}
    (hc : c.Valid (cubic d)) :
    0 < c.scale / c.square.coeff 0 ^ 2 ∧
      C (c.scale / c.square.coeff 0 ^ 2) * cubic d =
        C c.offset + X * sumSq c.first + (1 - X) * sumSq c.second ∧
      (∀ e ∈ c.first, e.2.natDegree ≤ 1) ∧ ∀ e ∈ c.second, e.2.natDegree ≤ 1 := by
  obtain ⟨ha, hb, hs⟩ := shape hd0 hd6 hc
  have hn : c.coreDegree (cubic d) = 2 * 1 + 1 := by
    simp [WeightedCertificate.coreDegree, ha, hb, hs, cubic_natDegree]
  have hcaps := hc.caps
  rw [hn, caps_odd] at hcaps
  set s := c.square.coeff 0
  have hS : c.square = C s := eq_C_of_natDegree_eq_zero hs
  have hs0 : s ≠ 0 := by
    intro h
    exact hc.square_ne (by rw [hS, h, C_0])
  refine ⟨div_pos hc.scale_pos (by positivity), ?_, hcaps.1, hcaps.2⟩
  have hid := hc.identity
  rw [WeightedCertificate.core, hn, core_odd, ha, hb, hS] at hid
  have h2 : (C (s ^ 2) : ℚ[X]) * C (1 / s ^ 2) = 1 := by
    rw [← C_mul, mul_one_div_cancel (by positivity), C_1]
  calc C (c.scale / s ^ 2) * cubic d = C (1 / s ^ 2) * (C c.scale * cubic d) := by
        rw [← mul_assoc, ← C_mul]
        ring_nf
    _ = _ := by
        rw [hid, ← C_pow]
        linear_combination (C c.offset + X * sumSq c.first + (1 - X) * sumSq c.second) * h2

/-- The plane curve of the weighted-square obstruction in the coordinates `(V, y)`. -/
def Curve (V y : ℚ) : Prop := 4 * V * y ^ 2 + 4 * V * (V - 1 / 2) * y = V ^ 2 - V / 4 + 1

/-- Coefficient comparison for one weighted square per group: either the second leading square
vanishes and `E = λ (d - 8)`, or `(V, y)` is a rational point of `Curve` with `V > 0` and
`E = λ (d - 32 V y^2)`. -/
theorem coeff_reduction {d lam E a b : ℚ} {F G : ℚ[X]} (hlam : 0 < lam) (hb : 0 ≤ b)
    (hF : F.natDegree ≤ 1) (hG : G.natDegree ≤ 1)
    (hid : C lam * cubic d = C E + X * (C a * F ^ 2) + (1 - X) * (C b * G ^ 2)) :
    E = lam * (d - 8) ∨ ∃ V y : ℚ, 0 < V ∧ Curve V y ∧ E = lam * (d - 32 * V * y ^ 2) := by
  set f₁ := F.coeff 1
  set f₀ := F.coeff 0
  set g₁ := G.coeff 1
  set g₀ := G.coeff 0
  rw [eq_X_add_C_of_natDegree_le_one hF, eq_X_add_C_of_natDegree_le_one hG] at hid
  have ev (t : ℚ) := congrArg (eval t) hid
  have e0 := ev 0
  have e1 := ev 1
  have em := ev (-1)
  have e2 := ev 2
  simp only [eval_mul, eval_C, cubic_eval, eval_add, eval_pow, eval_X, eval_sub, eval_one]
    at e0 e1 em e2
  have k0 : E = d * lam - b * g₀ ^ 2 := by linear_combination -e0
  have k1 : a * f₀ ^ 2 = 42 * lam - 2 * b * g₁ * g₀ + b * g₀ ^ 2 := by
    linear_combination (1 / 2 : ℚ) * e0 - e1 + (1 / 6 : ℚ) * e2 + (1 / 3 : ℚ) * em
  have k2 : 2 * (a * f₁ * f₀) = -80 * lam - b * g₁ ^ 2 + 2 * b * g₁ * g₀ := by
    linear_combination e0 - (1 / 2 : ℚ) * e1 - (1 / 2 : ℚ) * em
  have k3 : a * f₁ ^ 2 = 32 * lam + b * g₁ ^ 2 := by
    linear_combination -(1 / 2 : ℚ) * e0 + (1 / 2 : ℚ) * e1 - (1 / 6 : ℚ) * e2 + (1 / 6 : ℚ) * em
  -- the Gram relation `(a f₁²)(a f₀²) = (a f₁ f₀)²`
  have hR : (32 * lam + b * g₁ ^ 2) * (42 * lam - 2 * b * g₁ * g₀ + b * g₀ ^ 2) =
      ((-80 * lam - b * g₁ ^ 2 + 2 * b * g₁ * g₀) / 2) ^ 2 := by
    rw [← k3, ← k1, ← k2]
    ring
  by_cases hV : b * g₁ ^ 2 = 0
  · left
    have hbg : b * g₁ = 0 := by
      rcases mul_eq_zero.mp hV with h | h
      · rw [h, zero_mul]
      · rw [pow_eq_zero_iff two_ne_zero |>.mp h, mul_zero]
    have h3 : 2 * b * g₁ * g₀ = 0 := by linear_combination (2 * g₀) * hbg
    rw [hV, h3] at hR
    have h8 : 32 * lam * (b * g₀ ^ 2 - 8 * lam) = 0 := by linear_combination hR
    have : b * g₀ ^ 2 = 8 * lam := by
      have h32 : 32 * lam ≠ 0 := by positivity
      linear_combination (mul_eq_zero.mp h8).resolve_left h32
    rw [k0, this]
    ring
  · right
    have hb0 : 0 < b := lt_of_le_of_ne hb fun h => hV (by rw [← h, zero_mul])
    have hg : g₁ ≠ 0 := fun h => hV (by rw [h]; ring)
    refine ⟨b * g₁ ^ 2 / (32 * lam), -g₀ / g₁, by positivity, ?_, ?_⟩
    · have key : 4 * (b * g₁ ^ 2 / (32 * lam)) * (-g₀ / g₁) ^ 2 +
          4 * (b * g₁ ^ 2 / (32 * lam)) * (b * g₁ ^ 2 / (32 * lam) - 1 / 2) * (-g₀ / g₁) -
          ((b * g₁ ^ 2 / (32 * lam)) ^ 2 - b * g₁ ^ 2 / (32 * lam) / 4 + 1) =
          ((32 * lam + b * g₁ ^ 2) * (42 * lam - 2 * b * g₁ * g₀ + b * g₀ ^ 2) -
            ((-80 * lam - b * g₁ ^ 2 + 2 * b * g₁ * g₀) / 2) ^ 2) / (256 * lam ^ 2) := by
        field_simp
        ring
      unfold Curve
      rw [hR, sub_self, zero_div] at key
      linear_combination key
    · rw [k0]
      field_simp

end WeightedObstruction

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.WeightedObstruction.coeff_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.WeightedObstruction.coeff_reduction

/-- info: 'Navier.Semantics.UnitSign.WeightedObstruction.flat_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.WeightedObstruction.flat_identity
