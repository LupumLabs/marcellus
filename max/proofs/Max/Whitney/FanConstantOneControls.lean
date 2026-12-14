import Max.Whitney.FanConstantOne

/-! # Controls for the square fan tables

Each control is a statement about every family that realizes the tables of
`Max.FanConstantOneData`; `Max.FanConstantOneModel` constructs such families.

`corner_one_lap_holds`: let `b`, `g` realize `cornerGram`, `cornerLoad`, and let every `b i k` be
orthogonal to the finite-dimensional subspace `X`. For the first four targets of the corner word,
`mesh X b` at the centers `1, 2, 3, 0`, and the input `x = P g - Q g` of
`constant_one_fails_corner`, the absolute read of `g` is at most `‖x‖ * √(2 * loss w x)`. By
`constant_one_fails_corner` the bound fails for the whole corner word, of eight targets, at the
same input. Lean does not examine the words of five, six or seven targets.

`middle_eta_sq`: let `b`, `g` realize `middleGram`, `middleLoad`, and let every `b i k` be
orthogonal to `X`. Then `‖P g - Q g‖ ^ 2 = 187 / 4788`, the squared constant that
`constant_one_fails` compares against, where `P` and `Q` are the orthogonal projections onto
`X ⊔ span (b 0)` and onto `X`.
-/

namespace Max.FanConstantOneControls

open Matrix RemeshingProjectionCycle FanConstantOneData FanConstantOne
open scoped InnerProductSpace

set_option autoImplicit false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {b : Fin 4 → Fin 5 → H} {g : H}

/-- For `0 ≤ E` and `r ^ 2 ≤ E * L`, `|r| ≤ √E * √L`. -/
theorem abs_le_sqrt_mul {E L r : ℝ} (hE : 0 ≤ E) (h : r ^ 2 ≤ E * L) :
    |r| ≤ Real.sqrt E * Real.sqrt L := by
  rw [← Real.sqrt_mul hE, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h

/-- The first four targets of the corner word: the centers `1, 2, 3, 0`. -/
def cornerLap : List (Fin 4) := [1, 2, 3, 0]

private theorem lap_steps : stepsHold cornerGram cornerOrbit 0 0 cornerLap = true := by
  decide +kernel

private theorem lap_value :
    (cornerLoad ⬝ᵥ (cornerOrbit 4 - cornerOrbit 0)) ^ 2 ≤
      cornerOrbit 0 ⬝ᵥ (block cornerGram 0 0 *ᵥ cornerOrbit 0) *
        (cornerOrbit 0 ⬝ᵥ (block cornerGram 0 0 *ᵥ cornerOrbit 0) -
          cornerOrbit 4 ⬝ᵥ (block cornerGram 0 0 *ᵥ cornerOrbit 4)) := by
  decide +kernel

/-- Let `b`, `g` realize `cornerGram`, `cornerLoad`, and let every `b i k` be orthogonal to the
finite-dimensional subspace `X`. For the word with targets `mesh X b` at the centers `1, 2, 3, 0`
and the input `x = P g - Q g`, the absolute read of `g` is at most `‖x‖ * √(2 * loss w x)`. -/
theorem corner_one_lap_holds (X : Submodule ℝ H) [FiniteDimensional ℝ X]
    (tables : Tables cornerGram cornerLoad b g) (orth : ∀ i k, b i k ∈ Xᗮ) :
    let x := (X ⊔ Submodule.span ℝ (Set.range (b 0))).starProjection g - X.starProjection g
    let w := cornerLap.map (mesh X b)
    |⟪g, wordMap w x - x⟫_ℝ| ≤ ‖x‖ * Real.sqrt (2 * loss w x) := by
  intro x w
  have hx : x = ∑ k, (cornerOrbit 0 k : ℝ) • b 0 k := by
    change _ - _ = _
    rw [starProjection_sup X (orth 0), add_sub_cancel_left, projection_eq tables corner_projection]
  have word : wordMap w x = ∑ k, (cornerOrbit 4 k : ℝ) • b 0 k := by
    rw [hx]
    exact wordMap_path X tables corner_symm orth cornerOrbit cornerLap 0 0 lap_steps
  have eta : ‖x‖ ^ 2 = ((cornerOrbit 0 ⬝ᵥ (block cornerGram 0 0 *ᵥ cornerOrbit 0) : ℚ) : ℝ) := by
    rw [hx, ← real_inner_self_eq_norm_sq, inner_sums (tables.gram 0)]
  have twice : 2 * loss w x = ((cornerOrbit 0 ⬝ᵥ (block cornerGram 0 0 *ᵥ cornerOrbit 0) -
      cornerOrbit 4 ⬝ᵥ (block cornerGram 0 0 *ᵥ cornerOrbit 4) : ℚ) : ℝ) := by
    rw [word_loss, word, hx, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_sums (tables.gram 0), inner_sums (tables.gram 0), Rat.cast_sub]
  have read : ⟪g, wordMap w x - x⟫_ℝ =
      ((cornerLoad ⬝ᵥ (cornerOrbit 4 - cornerOrbit 0) : ℚ) : ℝ) := by
    rw [word, hx, inner_sub_right]
    simp only [inner_sum, real_inner_smul_right, tables.read, dotProduct, Pi.sub_apply,
      Rat.cast_sum, Rat.cast_mul, Rat.cast_sub]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [← Real.sqrt_sq (norm_nonneg x), eta, twice, read]
  apply abs_le_sqrt_mul
  · rw [← eta]
    positivity
  · exact_mod_cast lap_value

private theorem middle_norm :
    middleProjection ⬝ᵥ (block middleGram 0 0 *ᵥ middleProjection) = 187 / 4788 := by
  decide +kernel

/-- Let `b`, `g` realize `middleGram`, `middleLoad`, and let every `b i k` be orthogonal to the
finite-dimensional subspace `X`. Then `‖P g - Q g‖ ^ 2 = 187 / 4788`, where `P` and `Q` are the
orthogonal projections onto `X ⊔ span (b 0)` and onto `X`. -/
theorem middle_eta_sq (X : Submodule ℝ H) [FiniteDimensional ℝ X]
    (tables : Tables middleGram middleLoad b g) (orth : ∀ i k, b i k ∈ Xᗮ) :
    ‖(X ⊔ Submodule.span ℝ (Set.range (b 0))).starProjection g - X.starProjection g‖ ^ 2 =
      187 / 4788 := by
  rw [starProjection_sup X (orth 0), add_sub_cancel_left, projection_eq tables middle_projection,
    ← real_inner_self_eq_norm_sq, inner_sums (tables.gram 0), middle_norm]
  norm_num

end Max.FanConstantOneControls

/-- info: 'Max.FanConstantOneControls.corner_one_lap_holds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FanConstantOneControls.corner_one_lap_holds

/-- info: 'Max.FanConstantOneControls.middle_eta_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FanConstantOneControls.middle_eta_sq
