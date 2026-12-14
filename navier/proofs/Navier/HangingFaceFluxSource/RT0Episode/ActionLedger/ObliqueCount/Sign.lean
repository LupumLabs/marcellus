import Navier.Semantics.UnitSign.Certificate

/-! # Unit-interval sign certificates on rational intervals

A sign claim `f > 0` on `[lo, hi]` for a polynomial `f` of degree at most three is pulled back
to `[0, 1]` by `t ↦ lo + (hi - lo) t`. The pulled-back cubic `c₀ + c₁t + c₂t² + c₃t³ ∈ ℚ[X]`
carries a landed unit-interval certificate (`Navier.Semantics.UnitSign.Certificate`, claim
`Positive`): one dyadic leaf `[0, 1]` at formal degree `3`, scale `1`, square `1`. The leaf test
reads the Bernstein coefficients `c₀`, `c₀ + c₁/3`, `c₀ + 2c₁/3 + c₂/3`, `c₀ + c₁ + c₂ + c₃`,
which are those of `f` on `[lo, hi]`. Soundness is the landed `Certificate.Valid.pos`.
-/

open Polynomial Set
open Navier.Semantics.UnitSign Navier.Semantics.BernsteinEnclosure

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount

noncomputable section

/-- `c₀ + c₁ X + c₂ X² + c₃ X³`. -/
def cubic (c₀ c₁ c₂ c₃ : ℚ) : ℚ[X] := C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3

/-- The certificate of `Positive` for `cubic`: one leaf at formal degree `3`. -/
def cubicCertificate (c₀ c₁ c₂ c₃ : ℚ) : Certificate where
  scale := 1
  alpha := 0
  beta := 0
  square := 1
  cofactor := cubic c₀ c₁ c₂ c₃
  degree := 3
  leaves := [⟨0, 0⟩]

theorem aeval_cubic (c₀ c₁ c₂ c₃ : ℚ) (t : ℝ) :
    aeval t (cubic c₀ c₁ c₂ c₃) = c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 := by
  simp [cubic]

theorem cubicCertificate_positiveShape (c₀ c₁ c₂ c₃ : ℚ) :
    (cubicCertificate c₀ c₁ c₂ c₃).PositiveShape :=
  ⟨rfl, rfl, natDegree_one, one_ne_zero⟩

/-- The replay checks of `cubicCertificate`: four Bernstein coefficients on `[0, 1]`. -/
theorem cubicCertificate_valid {c₀ c₁ c₂ c₃ : ℚ} (h₀ : 0 < c₀) (h₁ : 0 ≤ c₀ + c₁ / 3)
    (h₂ : 0 ≤ c₀ + 2 * c₁ / 3 + c₂ / 3) (h₃ : 0 < c₀ + c₁ + c₂ + c₃) :
    (cubicCertificate c₀ c₁ c₂ c₃).Valid (cubic c₀ c₁ c₂ c₃) where
  scale_pos := one_pos
  factor := by simp [cubicCertificate]
  degree_le := by
    simp only [cubicCertificate, cubic]
    compute_degree
  tiling := by
    simp [cubicCertificate, DyadicTiling, Contiguous, Leaf.high, Leaf.low, Leaf.width]
  leaves_pass := by
    intro l hl
    simp only [cubicCertificate, List.mem_singleton] at hl
    subst hl
    have e : ∀ k : Fin 4, restricted 3 ((cubic c₀ c₁ c₂ c₃).map (algebraMap ℚ ℝ)) 0 1 k =
        ![(c₀ : ℝ), c₀ + c₁ / 3, c₀ + 2 * c₁ / 3 + c₂ / 3, c₀ + c₁ + c₂ + c₃] k := by
      intro k
      rw [restricted_unit]
      fin_cases k <;>
        simp [bernstein, controls, powers, Fin.sum_univ_four, cubic, coeff_X, coeff_C,
          coeff_X_pow, Nat.choose] <;> ring
    have q₀ : (0 : ℝ) < c₀ := by exact_mod_cast h₀
    have q₁ : (0 : ℝ) ≤ c₀ + c₁ / 3 := by exact_mod_cast h₁
    have q₂ : (0 : ℝ) ≤ c₀ + 2 * c₁ / 3 + c₂ / 3 := by exact_mod_cast h₂
    have q₃ : (0 : ℝ) < c₀ + c₁ + c₂ + c₃ := by exact_mod_cast h₃
    have low : (⟨0, 0⟩ : Leaf).low = 0 := by simp [Leaf.low]
    have width : (⟨0, 0⟩ : Leaf).width = 1 := by simp [Leaf.width]
    show Passes 3 ((cubic c₀ c₁ c₂ c₃).map (algebraMap ℚ ℝ)) (⟨0, 0⟩ : Leaf).low
      (⟨0, 0⟩ : Leaf).width
    rw [low, width]
    refine ⟨fun k => ?_, ?_, ?_⟩
    · rw [e]
      fin_cases k
      · exact q₀.le
      · exact q₁
      · exact q₂
      · exact q₃.le
    · rw [e]
      exact q₀
    · rw [e]
      exact q₃

/-- A certified pulled-back cubic is positive on `[lo, hi]`. -/
theorem pos_of_cubicCertificate {lo hi : ℝ} {f : ℝ → ℝ} {c₀ c₁ c₂ c₃ : ℚ} (h₀ : 0 < c₀)
    (h₁ : 0 ≤ c₀ + c₁ / 3) (h₂ : 0 ≤ c₀ + 2 * c₁ / 3 + c₂ / 3) (h₃ : 0 < c₀ + c₁ + c₂ + c₃)
    (pull : ∀ t : ℝ, (c₀ : ℝ) + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 = f (lo + (hi - lo) * t)) :
    ∀ z ∈ Icc lo hi, 0 < f z := by
  intro z hz
  obtain ⟨t, ht, rfl⟩ := Navier.Semantics.BernsteinEnclosure.affine_coordinate lo hi z hz
  rw [← pull, ← aeval_cubic]
  exact (cubicCertificate_valid h₀ h₁ h₂ h₃).pos (cubicCertificate_positiveShape _ _ _ _) t ht

/-- `c₀ + c₁ X + ⋯ + c₅ X⁵`. -/
def quintic (c₀ c₁ c₂ c₃ c₄ c₅ : ℚ) : ℚ[X] :=
  C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3 + C c₄ * X ^ 4 + C c₅ * X ^ 5

/-- The certificate of `Positive` for `quintic`: one leaf at formal degree `5`. -/
def quinticCertificate (c₀ c₁ c₂ c₃ c₄ c₅ : ℚ) : Certificate where
  scale := 1
  alpha := 0
  beta := 0
  square := 1
  cofactor := quintic c₀ c₁ c₂ c₃ c₄ c₅
  degree := 5
  leaves := [⟨0, 0⟩]

theorem aeval_quintic (c₀ c₁ c₂ c₃ c₄ c₅ : ℚ) (t : ℝ) :
    aeval t (quintic c₀ c₁ c₂ c₃ c₄ c₅) =
      c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 + c₅ * t ^ 5 := by
  simp [quintic]

/-- The replay checks of `quinticCertificate`: six Bernstein coefficients on `[0, 1]`. -/
theorem quinticCertificate_valid {c₀ c₁ c₂ c₃ c₄ c₅ : ℚ} (h₀ : 0 < c₀) (h₁ : 0 ≤ c₀ + c₁ / 5)
    (h₂ : 0 ≤ c₀ + 2 * c₁ / 5 + c₂ / 10) (h₃ : 0 ≤ c₀ + 3 * c₁ / 5 + 3 * c₂ / 10 + c₃ / 10)
    (h₄ : 0 ≤ c₀ + 4 * c₁ / 5 + 3 * c₂ / 5 + 2 * c₃ / 5 + c₄ / 5)
    (h₅ : 0 < c₀ + c₁ + c₂ + c₃ + c₄ + c₅) :
    (quinticCertificate c₀ c₁ c₂ c₃ c₄ c₅).Valid (quintic c₀ c₁ c₂ c₃ c₄ c₅) where
  scale_pos := one_pos
  factor := by simp [quinticCertificate]
  degree_le := by
    simp only [quinticCertificate, quintic]
    compute_degree
  tiling := by
    simp [quinticCertificate, DyadicTiling, Contiguous, Leaf.high, Leaf.low, Leaf.width]
  leaves_pass := by
    intro l hl
    simp only [quinticCertificate, List.mem_singleton] at hl
    subst hl
    have e : ∀ k : Fin 6,
        restricted 5 ((quintic c₀ c₁ c₂ c₃ c₄ c₅).map (algebraMap ℚ ℝ)) 0 1 k =
          ![(c₀ : ℝ), c₀ + c₁ / 5, c₀ + 2 * c₁ / 5 + c₂ / 10,
            c₀ + 3 * c₁ / 5 + 3 * c₂ / 10 + c₃ / 10,
            c₀ + 4 * c₁ / 5 + 3 * c₂ / 5 + 2 * c₃ / 5 + c₄ / 5,
            c₀ + c₁ + c₂ + c₃ + c₄ + c₅] k := by
      intro k
      rw [restricted_unit]
      fin_cases k <;>
        simp [bernstein, controls, powers, Fin.sum_univ_six, quintic, coeff_X, coeff_C,
          coeff_X_pow, Nat.choose] <;> ring
    have q₀ : (0 : ℝ) < c₀ := by exact_mod_cast h₀
    have q₁ : (0 : ℝ) ≤ c₀ + c₁ / 5 := by exact_mod_cast h₁
    have q₂ : (0 : ℝ) ≤ c₀ + 2 * c₁ / 5 + c₂ / 10 := by exact_mod_cast h₂
    have q₃ : (0 : ℝ) ≤ c₀ + 3 * c₁ / 5 + 3 * c₂ / 10 + c₃ / 10 := by exact_mod_cast h₃
    have q₄ : (0 : ℝ) ≤ c₀ + 4 * c₁ / 5 + 3 * c₂ / 5 + 2 * c₃ / 5 + c₄ / 5 := by
      exact_mod_cast h₄
    have q₅ : (0 : ℝ) < c₀ + c₁ + c₂ + c₃ + c₄ + c₅ := by exact_mod_cast h₅
    have low : (⟨0, 0⟩ : Leaf).low = 0 := by simp [Leaf.low]
    have width : (⟨0, 0⟩ : Leaf).width = 1 := by simp [Leaf.width]
    show Passes 5 ((quintic c₀ c₁ c₂ c₃ c₄ c₅).map (algebraMap ℚ ℝ)) (⟨0, 0⟩ : Leaf).low
      (⟨0, 0⟩ : Leaf).width
    rw [low, width]
    refine ⟨fun k => ?_, ?_, ?_⟩
    · rw [e]
      fin_cases k
      · exact q₀.le
      · exact q₁
      · exact q₂
      · exact q₃
      · exact q₄
      · exact q₅.le
    · rw [e]
      exact q₀
    · rw [e]
      exact q₅

/-- A certified pulled-back quintic is positive on `[lo, hi]`. -/
theorem pos_of_quinticCertificate {lo hi : ℝ} {f : ℝ → ℝ} {c₀ c₁ c₂ c₃ c₄ c₅ : ℚ}
    (h₀ : 0 < c₀) (h₁ : 0 ≤ c₀ + c₁ / 5) (h₂ : 0 ≤ c₀ + 2 * c₁ / 5 + c₂ / 10)
    (h₃ : 0 ≤ c₀ + 3 * c₁ / 5 + 3 * c₂ / 10 + c₃ / 10)
    (h₄ : 0 ≤ c₀ + 4 * c₁ / 5 + 3 * c₂ / 5 + 2 * c₃ / 5 + c₄ / 5)
    (h₅ : 0 < c₀ + c₁ + c₂ + c₃ + c₄ + c₅)
    (pull : ∀ t : ℝ, (c₀ : ℝ) + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 + c₅ * t ^ 5 =
      f (lo + (hi - lo) * t)) :
    ∀ z ∈ Icc lo hi, 0 < f z := by
  intro z hz
  obtain ⟨t, ht, rfl⟩ := Navier.Semantics.BernsteinEnclosure.affine_coordinate lo hi z hz
  rw [← pull, ← aeval_quintic]
  exact (quinticCertificate_valid h₀ h₁ h₂ h₃ h₄ h₅).pos ⟨rfl, rfl, natDegree_one, one_ne_zero⟩
    t ht

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount
