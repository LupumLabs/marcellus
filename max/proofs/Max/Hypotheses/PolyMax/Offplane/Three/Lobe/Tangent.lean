import Max.Hypotheses.PolyMax.Offplane.Three.Lobe.Orient

/-!
# The lobe of a triangle: the tangent of the loop in the frame

Three sites s of space, not on one line, with copy p in the complex plane (`Disc.copy`), and a
nonempty lobe (`Disc.lobe p`). For a parameter y and a real ψ let mⱼₖ = `Lobe.moment s y ψ j k`,
a₁ = 6m₁₂ − m₃₀, b₁ = 5m₂₁ − 2m₀₃, a₂ = 6m₂₁ − 4m₀₃ and b₂ = 2m₃₀ − 8m₁₂; `Lobe.delta s y ψ` is
Δ = b₁a₂ − a₁b₂. Write x ψ for the loop at ψ (`Disc.loop p ψ`), t for its velocity at ψ, Π for
the power of x ψ (`Triangle.power`) and v = √(−Π) e^{iψ/2}. The moments and Δ are taken at
y = x ψ.

* `Lobe.delta_loop`: Δ is positive.
* `Lobe.tangent`: the displacement of t (`Triangle.shift`) is
  v ((4m₀₃ − 6m₂₁)/(3Δ) + i (6m₁₂ − m₃₀)/(3Δ)).
* `Lobe.tangent_cusp`: if a₂ = 0, then b₂ ≠ 0 and t is −√(−Π)/(3b₂) times the kernel at ψ
  (`Triangle.kernel`).

Proofs. `delta_loop` is `Lobe.delta_pos` at x ψ (`Lobe.loop_far`, `Lobe.map_loop`). For
`tangent` write the displacement of t as v (d₁ + i d₂) with real d₁ and d₂. The derivative of
the map to the disc takes t to i e^{iψ}/3 (`Disc.loop_deriv`), and by `Lobe.linear_frame` to
−e^{iψ} ((a₁ + i b₁) d₁ + (a₂ + i b₂) d₂). So a₁d₁ + a₂d₂ = 0 and b₁d₁ + b₂d₂ = −1/3, hence
Δ d₁ = −a₂/3 and Δ d₂ = a₁/3. For `tangent_cusp`, a₂ = 0 gives Δ = −a₁b₂ > 0, so b₂ ≠ 0 and
a₁/(3Δ) = −1/(3b₂). Then t and −√(−Π)/(3b₂) times the kernel both have the displacement
−(√(−Π)/(3b₂)) i e^{iψ/2} (`Triangle.shift_kernel`), and a vector with displacement zero is
zero (`Triangle.shift_eq_zero`).
-/

namespace Max.Hypotheses.PolyMax.Offplane.Lobe

open Set Filter Topology Triangle ComplexConjugate
open scoped Real

set_option autoImplicit false
noncomputable section

variable {s : Fin 3 → Space} {x : ℝ × ℝ}

/-- For sites not on one line and a nonempty lobe, Δ = `delta` at the loop at ψ is
positive. -/
theorem delta_loop (line : ¬Collinear ℝ (Set.range s)) (ne : (Disc.lobe (Disc.copy s)).Nonempty)
    (ψ : ℝ) : 0 < delta s (Disc.loop (Disc.copy s) ψ) ψ :=
  delta_pos line (loop_far line ne ψ) (map_loop line ne ψ)

/-- For sites not on one line and a nonempty lobe, the displacement of the velocity of the loop
at ψ is √(−Π) e^{iψ/2} ((4m₀₃ − 6m₂₁)/(3Δ) + i (6m₁₂ − m₃₀)/(3Δ)), with Π the power, mⱼₖ the
moments and Δ = `delta` at the loop at ψ. -/
theorem tangent (line : ¬Collinear ℝ (Set.range s)) (ne : (Disc.lobe (Disc.copy s)).Nonempty)
    (ψ : ℝ) :
    shift s (deriv (Disc.loop (Disc.copy s)) ψ) =
      (Real.sqrt (-power s (Disc.loop (Disc.copy s) ψ)) : ℂ) *
        Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I) *
        ((((4 * moment s (Disc.loop (Disc.copy s) ψ) ψ 0 3 -
            6 * moment s (Disc.loop (Disc.copy s) ψ) ψ 2 1) /
            (3 * delta s (Disc.loop (Disc.copy s) ψ) ψ) : ℝ) : ℂ) +
          (((6 * moment s (Disc.loop (Disc.copy s) ψ) ψ 1 2 -
            moment s (Disc.loop (Disc.copy s) ψ) ψ 3 0) /
            (3 * delta s (Disc.loop (Disc.copy s) ψ) ψ) : ℝ) : ℂ) * Complex.I) := by
  have hx := loop_far line ne ψ
  have hΞ := map_loop line ne ψ
  have hd := Disc.loop_deriv (Disc.area_copy line) ne ψ
  have D := delta_loop line ne ψ
  generalize deriv (Disc.loop (Disc.copy s)) ψ = t at hd ⊢
  generalize Disc.loop (Disc.copy s) ψ = x at hx hΞ hd D ⊢
  have hQ := power_neg line hx
  obtain ⟨v, hv⟩ : ∃ v : ℂ,
      v = (Real.sqrt (-power s x) : ℂ) * Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I) :=
    ⟨_, rfl⟩
  have v0 : v ≠ 0 := by
    rw [hv]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne')
      (Complex.exp_ne_zero _)
  rw [← hv]
  -- Write the displacement of t as v d.
  obtain ⟨d, hdv⟩ : ∃ d, shift s t = v * d := ⟨shift s t / v, (mul_div_cancel₀ _ v0).symm⟩
  have L := linear_frame line hx hΞ (a := t) (d₁ := d.re) (d₂ := d.im)
    (by rw [hdv, hv, Complex.re_add_im])
  rw [hd] at L
  have E0 := Complex.exp_ne_zero (ψ * Complex.I)
  unfold Lobe.delta at D ⊢
  rw [hdv]
  generalize moment s x ψ 3 0 = m30 at L D ⊢
  generalize moment s x ψ 2 1 = m21 at L D ⊢
  generalize moment s x ψ 1 2 = m12 at L D ⊢
  generalize moment s x ψ 0 3 = m03 at L D ⊢
  generalize Complex.exp (ψ * Complex.I) = E at L E0
  -- (a₁ + i b₁) d₁ + (a₂ + i b₂) d₂ = −i/3.
  have L' : ((-1 / 3 : ℝ) : ℂ) * Complex.I =
      (((6 * m12 - m30 : ℝ) : ℂ) + ((5 * m21 - 2 * m03 : ℝ) : ℂ) * Complex.I) * d.re +
        (((6 * m21 - 4 * m03 : ℝ) : ℂ) + ((2 * m30 - 8 * m12 : ℝ) : ℂ) * Complex.I) * d.im := by
    apply mul_left_cancel₀ E0
    push_cast at L ⊢
    linear_combination -L
  have h1 := congrArg Complex.re L'
  have h2 := congrArg Complex.im L'
  simp at h1 h2
  have e1 : d.re = (4 * m03 - 6 * m21) /
      (3 * ((5 * m21 - 2 * m03) * (6 * m21 - 4 * m03) -
        (6 * m12 - m30) * (2 * m30 - 8 * m12))) := by
    rw [eq_div_iff (mul_pos (by norm_num) D).ne']
    linear_combination (3 * (2 * m30 - 8 * m12)) * h1 - 3 * (6 * m21 - 4 * m03) * h2
  have e2 : d.im = (6 * m12 - m30) /
      (3 * ((5 * m21 - 2 * m03) * (6 * m21 - 4 * m03) -
        (6 * m12 - m30) * (2 * m30 - 8 * m12))) := by
    rw [eq_div_iff (mul_pos (by norm_num) D).ne']
    linear_combination (-3 * (5 * m21 - 2 * m03)) * h1 + 3 * (6 * m12 - m30) * h2
  rw [← e1, ← e2, Complex.re_add_im]

/-- For sites not on one line and a nonempty lobe, let mⱼₖ be the moments and Π the power at the
loop at ψ. If 6m₂₁ − 4m₀₃ = 0, then 2m₃₀ − 8m₁₂ ≠ 0 and the velocity of the loop at ψ is
−√(−Π)/(3(2m₃₀ − 8m₁₂)) times the kernel at ψ. -/
theorem tangent_cusp (line : ¬Collinear ℝ (Set.range s))
    (ne : (Disc.lobe (Disc.copy s)).Nonempty) {ψ : ℝ}
    (h : 6 * moment s (Disc.loop (Disc.copy s) ψ) ψ 2 1 -
      4 * moment s (Disc.loop (Disc.copy s) ψ) ψ 0 3 = 0) :
    2 * moment s (Disc.loop (Disc.copy s) ψ) ψ 3 0 -
        8 * moment s (Disc.loop (Disc.copy s) ψ) ψ 1 2 ≠ 0 ∧
      deriv (Disc.loop (Disc.copy s)) ψ =
        (-(Real.sqrt (-power s (Disc.loop (Disc.copy s) ψ)) /
          (3 * (2 * moment s (Disc.loop (Disc.copy s) ψ) ψ 3 0 -
            8 * moment s (Disc.loop (Disc.copy s) ψ) ψ 1 2)))) • kernel s ψ := by
  have T := tangent line ne ψ
  have D := delta_loop line ne ψ
  generalize deriv (Disc.loop (Disc.copy s)) ψ = t at T ⊢
  generalize Disc.loop (Disc.copy s) ψ = x at T D h ⊢
  unfold Lobe.delta at T D
  generalize moment s x ψ 3 0 = m30 at T D h ⊢
  generalize moment s x ψ 2 1 = m21 at T D h ⊢
  generalize moment s x ψ 1 2 = m12 at T D h ⊢
  generalize moment s x ψ 0 3 = m03 at T D h ⊢
  have h' : 4 * m03 - 6 * m21 = 0 := by linarith
  rw [h] at T D
  rw [h'] at T
  have b0 : 2 * m30 - 8 * m12 ≠ 0 := by
    intro hb
    rw [hb] at D
    simp at D
  refine ⟨b0, ?_⟩
  have k : (6 * m12 - m30) /
      (3 * ((5 * m21 - 2 * m03) * 0 - (6 * m12 - m30) * (2 * m30 - 8 * m12))) =
      -1 / (3 * (2 * m30 - 8 * m12)) := by
    rw [div_eq_div_iff (mul_ne_zero three_ne_zero D.ne') (mul_ne_zero three_ne_zero b0)]
    ring
  rw [k, zero_div, Complex.ofReal_zero, zero_add] at T
  -- Both vectors have the same displacement.
  apply sub_eq_zero.mp
  apply shift_eq_zero line
  rw [shift_eq, map_sub, ← shift_eq, ← shift_eq, shift_smul, shift_kernel line, T]
  push_cast
  ring

end

end Max.Hypotheses.PolyMax.Offplane.Lobe
