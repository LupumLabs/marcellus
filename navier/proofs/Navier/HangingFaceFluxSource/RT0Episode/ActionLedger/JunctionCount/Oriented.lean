import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Data.Set.Card

/-! # Oriented roots of a cubic

Write `Q = (X - α)^μ R` with `μ` the multiplicity of `α`. The sign change of `Q` at a root of odd
multiplicity has the direction of `R(α)` (`changeValue`): `Q` has the sign of `R(α)` just right of
`α` and the opposite sign just left (`changeValue_right`, `changeValue_left`). With an affine
`D`, call `α` eligible for `σ` when `α > 0`, `α` is a root of odd multiplicity, `D(α) ≠ 0` and
`σ R(α) D(α) > 0`; for `σ = ±1` this says that the direction times the sign of `D(α)` is `σ`.
At degree at most three at most two roots are eligible for any `σ` (`eligible_le_two`): three
eligible roots would be simple with alternating directions, so `D` would change sign twice.
Two is attained (`eligible_two_attained`), and a quartic has three eligible roots
(`quartic_three_eligible`).
-/

open Polynomial Filter Topology Set

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount

/-- `R(α)` for `Q = (X - α)^μ R`, `μ` the multiplicity of `α` in `Q`. -/
noncomputable def changeValue (Q : ℝ[X]) (α : ℝ) : ℝ :=
  (Q /ₘ (X - C α) ^ Q.rootMultiplicity α).eval α

theorem eval_eq_pow_mul (Q : ℝ[X]) (α t : ℝ) :
    Q.eval t = (t - α) ^ Q.rootMultiplicity α *
      (Q /ₘ (X - C α) ^ Q.rootMultiplicity α).eval t := by
  conv_lhs => rw [← pow_mul_divByMonic_rootMultiplicity_eq Q α]
  simp [eval_mul, eval_pow]

theorem eventually_cofactor {Q : ℝ[X]} (hQ : Q ≠ 0) (α : ℝ) :
    ∀ᶠ t in 𝓝 α, 0 < changeValue Q α * (Q /ₘ (X - C α) ^ Q.rootMultiplicity α).eval t := by
  have hc : changeValue Q α ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero α hQ
  have hcont : ContinuousAt
      (fun t => changeValue Q α * (Q /ₘ (X - C α) ^ Q.rootMultiplicity α).eval t) α :=
    (continuous_const.mul (Polynomial.continuous _)).continuousAt
  refine hcont.eventually (lt_mem_nhds ?_)
  have : 0 < changeValue Q α * changeValue Q α := mul_self_pos.2 hc
  simpa [changeValue] using this

/-- Just right of a root, `Q` has the sign of `changeValue`. -/
theorem changeValue_right {Q : ℝ[X]} (hQ : Q ≠ 0) (α : ℝ) :
    ∀ᶠ t in 𝓝[>] α, 0 < changeValue Q α * Q.eval t := by
  filter_upwards [nhdsWithin_le_nhds (eventually_cofactor hQ α), self_mem_nhdsWithin]
    with t h ht
  rw [eval_eq_pow_mul Q α t, mul_left_comm]
  exact mul_pos (pow_pos (sub_pos.2 ht) _) h

/-- Just left of a root of odd multiplicity, `Q` has the sign opposite to `changeValue`. -/
theorem changeValue_left {Q : ℝ[X]} (hQ : Q ≠ 0) {α : ℝ} (hodd : Odd (Q.rootMultiplicity α)) :
    ∀ᶠ t in 𝓝[<] α, changeValue Q α * Q.eval t < 0 := by
  filter_upwards [nhdsWithin_le_nhds (eventually_cofactor hQ α), self_mem_nhdsWithin]
    with t h ht
  rw [eval_eq_pow_mul Q α t, mul_left_comm]
  exact mul_neg_of_neg_of_pos (hodd.pow_neg (sub_neg.2 ht)) h

/-- A positive root of odd multiplicity, with `D(α) ≠ 0`, whose direction times the sign of
`D(α)` is the sign of `σ`. -/
def Eligible (Q : ℝ[X]) (D : ℝ → ℝ) (σ α : ℝ) : Prop :=
  0 < α ∧ Q.IsRoot α ∧ Odd (Q.rootMultiplicity α) ∧ D α ≠ 0 ∧ 0 < σ * changeValue Q α * D α

/-- A simple root: `Q = (X - α) R` with `R(α) ≠ 0` has multiplicity one and direction `R(α)`. -/
theorem simple_root {Q R : ℝ[X]} {α : ℝ} (hQ : Q = (X - C α) * R) (hR : R.eval α ≠ 0) :
    Q.rootMultiplicity α = 1 ∧ changeValue Q α = R.eval α := by
  have hR0 : R ≠ 0 := by
    rintro rfl
    simp at hR
  have hmult : Q.rootMultiplicity α = 1 := by
    rw [hQ, mul_comm, ← pow_one (X - C α), rootMultiplicity_mul_X_sub_C_pow hR0,
      rootMultiplicity_eq_zero hR]
  refine ⟨hmult, ?_⟩
  unfold changeValue
  rw [hmult, pow_one, hQ, mul_divByMonic_cancel_left _ (monic_X_sub_C α)]

/-- Three distinct roots of a nonzero polynomial of degree at most three factor it. -/
theorem eq_of_three_roots {Q : ℝ[X]} (hQ : Q ≠ 0) (hdeg : Q.natDegree ≤ 3) {α₁ α₂ α₃ : ℝ}
    (h₁₂ : α₁ ≠ α₂) (h₁₃ : α₁ ≠ α₃) (h₂₃ : α₂ ≠ α₃) (r₁ : Q.IsRoot α₁) (r₂ : Q.IsRoot α₂)
    (r₃ : Q.IsRoot α₃) : ∃ k ≠ 0, Q = (X - C α₁) * ((X - C α₂) * ((X - C α₃) * C k)) := by
  set Q₁ := Q /ₘ (X - C α₁)
  have e₁ : (X - C α₁) * Q₁ = Q := mul_divByMonic_eq_iff_isRoot.2 r₁
  have r₂' : Q₁.IsRoot α₂ := by
    have h := r₂
    rw [← e₁, IsRoot, eval_mul] at h
    simpa [sub_ne_zero.2 h₁₂.symm] using h
  set Q₂ := Q₁ /ₘ (X - C α₂)
  have e₂ : (X - C α₂) * Q₂ = Q₁ := mul_divByMonic_eq_iff_isRoot.2 r₂'
  have r₃' : Q₂.IsRoot α₃ := by
    have h := r₃
    rw [← e₁, ← e₂, IsRoot, eval_mul, eval_mul] at h
    simpa [sub_ne_zero.2 h₁₃.symm, sub_ne_zero.2 h₂₃.symm] using h
  set Q₃ := Q₂ /ₘ (X - C α₃)
  have e₃ : (X - C α₃) * Q₃ = Q₂ := mul_divByMonic_eq_iff_isRoot.2 r₃'
  have hQ₃ : Q₃ ≠ 0 := by
    rintro h
    apply hQ
    rw [← e₁, ← e₂, ← e₃, h]
    simp
  have hQ₂ : Q₂ ≠ 0 := by
    rw [← e₃]
    exact mul_ne_zero (X_sub_C_ne_zero α₃) hQ₃
  have hQ₁ : Q₁ ≠ 0 := by
    rw [← e₂]
    exact mul_ne_zero (X_sub_C_ne_zero α₂) hQ₂
  have hd : Q.natDegree = 3 + Q₃.natDegree := by
    rw [← e₁, ← e₂, ← e₃]
    rw [natDegree_mul (X_sub_C_ne_zero α₁) (mul_ne_zero (X_sub_C_ne_zero α₂)
      (mul_ne_zero (X_sub_C_ne_zero α₃) hQ₃)), natDegree_mul (X_sub_C_ne_zero α₂)
      (mul_ne_zero (X_sub_C_ne_zero α₃) hQ₃), natDegree_mul (X_sub_C_ne_zero α₃) hQ₃]
    simp only [natDegree_X_sub_C]
    ring
  have h0 : Q₃.natDegree = 0 := by omega
  refine ⟨Q₃.coeff 0, ?_, ?_⟩
  · intro h
    apply hQ₃
    rw [eq_C_of_natDegree_eq_zero h0, h, C_0]
  · rw [← e₁, ← e₂, ← e₃, ← eq_C_of_natDegree_eq_zero h0]

/-- Three distinct elements of a set of reals, in increasing order. -/
theorem exists_three_sorted {S : Set ℝ} (h : 2 < S.encard) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x < y ∧ y < z := by
  obtain ⟨t, hts, ht⟩ := Set.exists_subset_encard_eq (show (3 : ℕ∞) ≤ S.encard from
    Order.add_one_le_of_lt h)
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Set.encard_eq_three.1 ht
  have hx : x ∈ S := hts (by simp)
  have hy : y ∈ S := hts (by simp)
  have hz : z ∈ S := hts (by simp)
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hyz with h3 | h3
  · exact ⟨x, hx, y, hy, z, hz, h1, h3⟩
  · exact ⟨x, hx, z, hz, y, hy, h2, h3⟩
  · exact absurd (h1.trans h3) (not_lt.2 h2.le)
  · exact ⟨z, hz, x, hx, y, hy, h2, h1⟩
  · exact ⟨y, hy, x, hx, z, hz, h1, h2⟩
  · exact absurd (h3.trans h1) (not_lt.2 h2.le)
  · exact ⟨y, hy, z, hz, x, hx, h3, h2⟩
  · exact ⟨z, hz, y, hy, x, hx, h3, h1⟩

/-- **N5.** At degree at most three, at most two positive odd-multiplicity roots are eligible for
a given orientation `σ` against an affine `D(r) = d₀ + d₁ r`. -/
theorem eligible_le_two {Q : ℝ[X]} (hQ : Q ≠ 0) (hdeg : Q.natDegree ≤ 3) (d₀ d₁ σ : ℝ) :
    {α | Eligible Q (fun r => d₀ + d₁ * r) σ α}.encard ≤ 2 := by
  by_contra hlt
  obtain ⟨α₁, h₁, α₂, h₂, α₃, h₃, l₁₂, l₂₃⟩ := exists_three_sorted (not_le.1 hlt)
  obtain ⟨k, hk, hQk⟩ := eq_of_three_roots hQ hdeg l₁₂.ne (l₁₂.trans l₂₃).ne l₂₃.ne h₁.2.1
    h₂.2.1 h₃.2.1
  have c₁ := (simple_root (Q := Q) (α := α₁) (R := (X - C α₂) * ((X - C α₃) * C k)) hQk (by
    simp [sub_ne_zero.2 l₁₂.ne, sub_ne_zero.2 (l₁₂.trans l₂₃).ne, hk])).2
  have c₂ := (simple_root (Q := Q) (α := α₂) (R := (X - C α₁) * ((X - C α₃) * C k))
    (by rw [hQk]; ring) (by
    simp [sub_ne_zero.2 l₁₂.ne', sub_ne_zero.2 l₂₃.ne, hk])).2
  have c₃ := (simple_root (Q := Q) (α := α₃) (R := (X - C α₁) * ((X - C α₂) * C k))
    (by rw [hQk]; ring) (by
    simp [sub_ne_zero.2 (l₁₂.trans l₂₃).ne', sub_ne_zero.2 l₂₃.ne', hk])).2
  have p₁ := h₁.2.2.2.2
  have p₂ := h₂.2.2.2.2
  have p₃ := h₃.2.2.2.2
  rw [c₁] at p₁
  rw [c₂] at p₂
  rw [c₃] at p₃
  simp only [eval_mul, eval_sub, eval_X, eval_C] at p₁ p₂ p₃
  -- `u Dᵢ` has signs `+, -, +` for `u = σ k`, impossible for affine `D`.
  set u := σ * k
  have q₁ : 0 < u * (d₀ + d₁ * α₁) := by
    have hpos : 0 < (α₁ - α₂) * (α₁ - α₃) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have : 0 < (α₁ - α₂) * (α₁ - α₃) * (u * (d₀ + d₁ * α₁)) := by linarith [p₁]
    exact pos_of_mul_pos_right this hpos.le
  have q₂ : u * (d₀ + d₁ * α₂) < 0 := by
    have hneg : 0 < (α₂ - α₁) * (α₃ - α₂) := mul_pos (by linarith) (by linarith)
    have : 0 < (α₂ - α₁) * (α₃ - α₂) * (-(u * (d₀ + d₁ * α₂))) := by linarith [p₂]
    linarith [pos_of_mul_pos_right this hneg.le]
  have q₃ : 0 < u * (d₀ + d₁ * α₃) := by
    have hpos : 0 < (α₃ - α₁) * (α₃ - α₂) := mul_pos (by linarith) (by linarith)
    have : 0 < (α₃ - α₁) * (α₃ - α₂) * (u * (d₀ + d₁ * α₃)) := by linarith [p₃]
    exact pos_of_mul_pos_right this hpos.le
  have aff : (α₃ - α₁) * (u * (d₀ + d₁ * α₂)) =
      (α₃ - α₂) * (u * (d₀ + d₁ * α₁)) + (α₂ - α₁) * (u * (d₀ + d₁ * α₃)) := by ring
  nlinarith

/-- **N5.** Two eligible roots occur: `(X - 1)(X - 2)(X - 3)` against `D = 1` with `σ = 1`. -/
theorem eligible_two_attained :
    {α | Eligible ((X - C 1) * ((X - C 2) * (X - C 3))) (fun r => 1 + 0 * r) 1 α}.encard = 2 := by
  set Q : ℝ[X] := (X - C 1) * ((X - C 2) * (X - C 3))
  have hQ : Q ≠ 0 := ((monic_X_sub_C 1).mul ((monic_X_sub_C 2).mul (monic_X_sub_C 3))).ne_zero
  have hdeg : Q.natDegree ≤ 3 := by
    simp only [Q]
    compute_degree
  refine le_antisymm (eligible_le_two hQ hdeg 1 0 1) ?_
  have s₁ := simple_root (R := (X - C 2) * (X - C 3)) (Q := Q) (α := 1) rfl (by norm_num)
  have s₃ := simple_root (R := (X - C 1) * (X - C 2)) (Q := Q) (α := 3)
    (by simp only [Q]; ring) (by norm_num)
  have e₁ : Eligible Q (fun r => 1 + 0 * r) 1 1 := by
    refine ⟨one_pos, by simp [Q], by rw [s₁.1]; exact odd_one, by norm_num, ?_⟩
    rw [s₁.2]
    norm_num
  have e₃ : Eligible Q (fun r => 1 + 0 * r) 1 3 := by
    refine ⟨by norm_num, by simp [Q], by rw [s₃.1]; exact odd_one, by norm_num, ?_⟩
    rw [s₃.2]
    norm_num
  calc (2 : ℕ∞) = ({1, 3} : Set ℝ).encard := (Set.encard_pair (by norm_num)).symm
    _ ≤ _ := Set.encard_le_encard (by
      intro x hx
      rcases hx with rfl | rfl
      · exact e₁
      · exact e₃)

/-- **N5.** The bound fails at degree four: `(X - 1)(X - 2)(X - 3)(X - 4)` against
`D(r) = r - 3/2` has three roots eligible for `σ = 1`, namely `1, 2, 4`. -/
theorem quartic_three_eligible :
    2 < {α | Eligible ((X - C 1) * ((X - C 2) * ((X - C 3) * (X - C 4))))
      (fun r => -3 / 2 + 1 * r) 1 α}.encard := by
  set Q : ℝ[X] := (X - C 1) * ((X - C 2) * ((X - C 3) * (X - C 4)))
  have s₁ := simple_root (R := (X - C 2) * ((X - C 3) * (X - C 4))) (Q := Q) (α := 1) rfl
    (by norm_num)
  have s₂ := simple_root (R := (X - C 1) * ((X - C 3) * (X - C 4))) (Q := Q) (α := 2)
    (by simp only [Q]; ring) (by norm_num)
  have s₄ := simple_root (R := (X - C 1) * ((X - C 2) * (X - C 3))) (Q := Q) (α := 4)
    (by simp only [Q]; ring) (by norm_num)
  have e₁ : Eligible Q (fun r => -3 / 2 + 1 * r) 1 1 := by
    refine ⟨one_pos, by simp [Q], by rw [s₁.1]; exact odd_one, by norm_num, ?_⟩
    rw [s₁.2]
    norm_num
  have e₂ : Eligible Q (fun r => -3 / 2 + 1 * r) 1 2 := by
    refine ⟨by norm_num, by simp [Q], by rw [s₂.1]; exact odd_one, by norm_num, ?_⟩
    rw [s₂.2]
    norm_num
  have e₄ : Eligible Q (fun r => -3 / 2 + 1 * r) 1 4 := by
    refine ⟨by norm_num, by simp [Q], by rw [s₄.1]; exact odd_one, by norm_num, ?_⟩
    rw [s₄.2]
    norm_num
  have h3 : ({1, 2, 4} : Set ℝ).encard = 3 := Set.encard_eq_three.2
    ⟨1, 2, 4, by norm_num, by norm_num, by norm_num, rfl⟩
  calc (2 : ℕ∞) < 3 := by norm_num
    _ = ({1, 2, 4} : Set ℝ).encard := h3.symm
    _ ≤ _ := Set.encard_le_encard (by
      intro x hx
      rcases hx with rfl | rfl | rfl
      · exact e₁
      · exact e₂
      · exact e₄)

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount
