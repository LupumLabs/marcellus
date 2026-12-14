import Navier.Grid3.VortexStretching.TriadContinuum

/-! Integer Fourier modes on the physical cube, with the Cartesian origin of the triad phases. -/

namespace Navier.Grid3.VortexStretching.TriadFourierMode

open MeasureTheory TriadContinuum

set_option autoImplicit false
noncomputable section

abbrev Word := Fin 3 → ℤ

/-- The M and N arguments are `theta * (x+y-1/2)` and `theta * (z+1/2)`. -/
def angle (k : Word) (p : Point) : ℝ :=
  theta * (k 0 * (p 0 - 1 / 2) + k 1 * p 1 + k 2 * (p 2 + 1 / 2))

def character (k : Word) (p : Point) : ℂ := Complex.exp ((angle k p : ℂ) * Complex.I)

theorem character_mul (k h : Word) (p : Point) :
    character k p * character h p = character (k + h) p := by
  rw [character, character, character, ← Complex.exp_add]
  congr 1
  simp [angle, add_mul]
  ring

theorem character_neg (k : Word) (p : Point) : character (-k) p = star (character k p) := by
  simp only [character, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  congr 1
  simp [angle]
  ring

private theorem angle_line (k : Word) (p : Point) (j : Fin 3) (t : ℝ) :
    angle k (p + t • Pi.single j (1 : ℝ)) = angle k p + theta * k j * t := by
  fin_cases j <;> simp [angle] <;> ring

private def axisMode (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp ((theta * Complex.I * n) * x)

private theorem character_line (k : Word) (p : Point) (j : Fin 3) (t : ℝ) :
    character k (p + t • Pi.single j (1 : ℝ)) = character k p * axisMode (k j) t := by
  simp only [character, angle_line, axisMode, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem axisMode_six (n : ℤ) : axisMode n 6 = 1 := by
  rw [axisMode, ← Complex.exp_int_mul_two_pi_mul_I n]
  congr 1
  unfold theta
  push_cast
  ring

theorem character_periodic (k : Word) (p : Point) (j : Fin 3) :
    character k (p + (6 : ℝ) • Pi.single j (1 : ℝ)) = character k p := by
  rw [character_line, axisMode_six, mul_one]

theorem character_line_hasDerivAt (k : Word) (p : Point) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => character k (p + t • Pi.single j (1 : ℝ)))
      ((theta * Complex.I * k j) * character k p) 0 := by
  simp_rw [character_line]
  have h := ((hasDerivAt_id (0 : ℂ)).const_mul ((theta : ℂ) * Complex.I * k j)).cexp.comp_ofReal
  simpa [axisMode, id_eq, mul_comm] using h.const_mul (character k p)

/-- Integration in one coordinate annihilates every nonzero integer harmonic. -/
private theorem integral_axisMode (n : ℤ) :
    (∫ x in Set.Icc (0 : ℝ) 6, axisMode n x) = if n = 0 then 6 else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  by_cases hn : n = 0
  · subst n
    simp [axisMode]
  · have hc : (theta : ℂ) * Complex.I * n ≠ 0 := by
      have hθ : theta ≠ 0 := (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 3)).ne'
      exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hθ) Complex.I_ne_zero) (by exact_mod_cast hn)
    simp only [if_neg hn, axisMode, integral_exp_mul_complex hc, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero]
    rw [show Complex.exp ((theta * Complex.I * n) * (6 : ℝ)) = 1 from axisMode_six n]
    simp

private theorem cubeIntegrable {f : ℝ × ℝ × ℝ → ℂ} (hf : Continuous f) : IntegrableOn f cube :=
  hf.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))

@[fun_prop] theorem continuous_character (k : Word) : Continuous (character k) := by
  unfold character angle
  fun_prop

/-- Orthogonality on the actual Cartesian cube with Lebesgue volume. -/
theorem integral_character (k : Word) :
    (∫ p in cube, character k ![p.1, p.2.1, p.2.2]) =
      if ∀ d, k d = 0 then (6 : ℂ) ^ 3 else 0 := by
  let offset := Complex.exp ((theta : ℂ) * Complex.I * ((k 2 : ℂ) - k 0) / 2)
  have factor (x y z : ℝ) : character k ![x, y, z] = offset *
      (axisMode (k 0) x * (axisMode (k 1) y * axisMode (k 2) z)) := by
    simp only [character, angle, axisMode, offset, ← Complex.exp_add]
    congr 1
    simp
    ring
  simp_rw [factor]
  let side := Set.Icc (0 : ℝ) 6
  rw [integral_const_mul, cube, Measure.volume_eq_prod ℝ (ℝ × ℝ),
    setIntegral_prod_mul (μ := volume) (ν := volume) (axisMode (k 0))
      (fun p : ℝ × ℝ => axisMode (k 1) p.1 * axisMode (k 2) p.2) side (side ×ˢ side),
    Measure.volume_eq_prod ℝ ℝ,
    setIntegral_prod_mul (μ := volume) (ν := volume) (axisMode (k 1)) (axisMode (k 2)) side side]
  dsimp only [side]
  have hz : (∀ d, k d = 0) ↔ k 0 = 0 ∧ k 1 = 0 ∧ k 2 = 0 :=
    ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h₀, h₁, h₂⟩ d => by fin_cases d <;> assumption⟩
  simp only [integral_axisMode, hz]
  by_cases h₀ : k 0 = 0 <;> by_cases h₁ : k 1 = 0 <;> by_cases h₂ : k 2 = 0 <;>
    norm_num [h₀, h₁, h₂, offset]

/-- A finite Fourier sum integrates term by term on the cube. -/
theorem integral_sum {ι : Type*} [Fintype ι] (c : ι → ℂ) (k : ι → Word) :
    (∫ p in cube, ∑ i, c i * character (k i) ![p.1, p.2.1, p.2.2]) =
      (6 : ℂ) ^ 3 * ∑ i, if ∀ d, k i d = 0 then c i else 0 := by
  classical
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, integral_character]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> ring
  · intro i _
    apply cubeIntegrable
    exact continuous_const.mul ((continuous_character _).comp (by fun_prop))

end

end Navier.Grid3.VortexStretching.TriadFourierMode
