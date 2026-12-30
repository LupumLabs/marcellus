import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! # The chain inequality for maxima on the side of near charges (algebra)

Setting of `reports/Pole.txt`, claim C1. In the chart `u = (1 / r_a, 1 / r_b)` of the half-plane
`H+` the potential is `f = P - α u_a - β u_b`, and `P = P_far + ∑ q_k φ_k` with `P_far` the
potential of the positive charges of the closed lower half-plane and `φ_k = 1 / r_{p_k}` the
near charges. For two points `x₁`, `x₂` write `D g = g x₁ + ⟨grad_u g x₁, u x₂ - u x₁⟩ - g x₂`
for the defect of a function `g`, and `R¹ g`, `R² g` for the pairings of the kernels `A¹`, `A²`
of the support certificate with the edge weights of `-Hess_u g / 3` at `x₁` and at `x₂`. All
three are linear in `g`.

* The support certificate (Theorem 1 of the support report, Lean core
  `Support/Core.lean`, `source_certificate`) is `R¹ P_far + R² P_far ≤ D P_far`.
* At a local maximum of `f` the form of `-Hess_u P / 3` is nonnegative, so `0 ≤ R¹ P` when `x₁`
  is a maximum and `0 ≤ R² P` when `x₂` is one (`Support/Core.lean`, `A1_pairing`,
  `A2_pairing`).
* If `x₁`, `x₂` are critical points of one `f`, `D P = f x₁ - f x₂`.

`chain_step` combines the three: the level difference of two maxima is at least the defect of
the near part, `Ψ = D - R¹ - R²` of `∑ q_k φ_k`. The other statements are its consequences for
several maxima: along every path of maxima the sum of `Ψ` is at most the drop of the level,
around every cycle it is at most `0`, and `Ψ` from a lower to a higher maximum is at most `0`.

Nothing here is specific to the potential: the file is the linear arithmetic of the claim, in
the shape in which it composes with `Support/Core.lean`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.Chain

/-- One step. `D`, `F₁`, `F₂` are the defect and the two pairings of the far part, `Dn`, `N₁`,
`N₂` those of the near part, `T₁`, `T₂` the pairings of the whole potential (nonnegative at
maxima). Then the defect of the whole potential is at least `Ψ` of the near part. -/
theorem chain_step {D Dn F₁ F₂ N₁ N₂ T₁ T₂ : ℝ} (cert : F₁ + F₂ ≤ D) (s₁ : T₁ = F₁ + N₁)
    (s₂ : T₂ = F₂ + N₂) (h₁ : 0 ≤ T₁) (h₂ : 0 ≤ T₂) : Dn - N₁ - N₂ ≤ D + Dn := by
  linarith

/-- The same with the level difference: if moreover the defect of the whole potential is the
difference of the levels `c₁ - c₂` (both points are critical for one potential), then
`Ψ ≤ c₁ - c₂`. -/
theorem level_step {D Dn F₁ F₂ N₁ N₂ T₁ T₂ c₁ c₂ : ℝ} (cert : F₁ + F₂ ≤ D)
    (s₁ : T₁ = F₁ + N₁) (s₂ : T₂ = F₂ + N₂) (h₁ : 0 ≤ T₁) (h₂ : 0 ≤ T₂)
    (lev : D + Dn = c₁ - c₂) : Dn - N₁ - N₂ ≤ c₁ - c₂ := by
  linarith [chain_step (Dn := Dn) cert s₁ s₂ h₁ h₂]

variable {ι : Type*}

/-- A strict form: when the certificate of the far part is strict (a far charge of the open
half-plane and two distinct points), so is the conclusion. -/
theorem level_step_strict {D Dn F₁ F₂ N₁ N₂ T₁ T₂ c₁ c₂ : ℝ} (cert : F₁ + F₂ < D)
    (s₁ : T₁ = F₁ + N₁) (s₂ : T₂ = F₂ + N₂) (h₁ : 0 ≤ T₁) (h₂ : 0 ≤ T₂)
    (lev : D + Dn = c₁ - c₂) : Dn - N₁ - N₂ < c₁ - c₂ := by
  linarith

/-- From a lower maximum to a higher one the defect of the near part is not positive. -/
theorem defect_nonpos_of_le (c : ι → ℝ) (Ψ : ι → ι → ℝ) (h : ∀ i j, Ψ i j ≤ c i - c j) {i j : ι}
    (hc : c i ≤ c j) : Ψ i j ≤ 0 := by
  linarith [h i j]

/-- Two maxima: the symmetric sum of the defects of the near part is not positive. -/
theorem two_cycle (c : ι → ℝ) (Ψ : ι → ι → ℝ) (h : ∀ i j, Ψ i j ≤ c i - c j) (i j : ι) :
    Ψ i j + Ψ j i ≤ 0 := by
  linarith [h i j, h j i]

/-- Three maxima: the sum around the triangle is not positive (in either direction). -/
theorem three_cycle (c : ι → ℝ) (Ψ : ι → ι → ℝ) (h : ∀ i j, Ψ i j ≤ c i - c j) (i j k : ι) :
    Ψ i j + Ψ j k + Ψ k i ≤ 0 := by
  linarith [h i j, h j k, h k i]

/-- Sum of `Ψ` along the path `a, l₀, l₁, ...`. -/
def pathSum (Ψ : ι → ι → ℝ) : ι → List ι → ℝ
  | _, [] => 0
  | a, b :: l => Ψ a b + pathSum Ψ b l

/-- Last vertex of the path `a, l₀, l₁, ...`. -/
def pathEnd : ι → List ι → ι
  | a, [] => a
  | _, b :: l => pathEnd b l

/-- Along a path of maxima the sum of the defects is at most the drop of the level. -/
theorem pathSum_le (c : ι → ℝ) (Ψ : ι → ι → ℝ) (h : ∀ i j, Ψ i j ≤ c i - c j) (a : ι)
    (l : List ι) : pathSum Ψ a l ≤ c a - c (pathEnd a l) := by
  induction l generalizing a with
  | nil => simp [pathSum, pathEnd]
  | cons b l ih =>
    have hb := ih b
    have hab := h a b
    simp only [pathSum, pathEnd]
    linarith

/-- Around every cycle of maxima the sum of the defects is not positive. -/
theorem cycle_le (c : ι → ℝ) (Ψ : ι → ι → ℝ) (h : ∀ i j, Ψ i j ≤ c i - c j) (a : ι)
    (l : List ι) : pathSum Ψ a l + Ψ (pathEnd a l) a ≤ 0 := by
  linarith [pathSum_le c Ψ h a l, h (pathEnd a l) a]

/-- With several near charges the defect is the sum of the defects of the charges, so the
conclusions hold for `Ψ i j = ∑ k, q k * ψ k i j`; in particular some near charge has a
negative symmetric defect at every pair of maxima at which the far certificate is strict. -/
theorem exists_neg_of_sum_neg {κ : Type*} (s : Finset κ) (q : κ → ℝ) (hq : ∀ k ∈ s, 0 ≤ q k)
    (σ : κ → ℝ) (h : ∑ k ∈ s, q k * σ k < 0) : ∃ k ∈ s, σ k < 0 := by
  by_contra hne
  have hall : ∀ k ∈ s, 0 ≤ q k * σ k := fun k hk =>
    mul_nonneg (hq k hk) (not_lt.mp fun hlt => hne ⟨k, hk, hlt⟩)
  exact absurd h (not_lt.mpr (Finset.sum_nonneg hall))

end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.Chain
