import Navier.Stokes3Analytic.FiniteWaveResponse.Schur
import Mathlib.Tactic.NormNum

/-! Failure cases for replacing the complement inverse or discarding parts of the response budget. -/

set_option autoImplicit false

namespace Navier.Stokes3Analytic.FiniteWaveResponse

open ContinuousLinearMap

noncomputable section

private def scalar (s : ℂ) : ℂ →L[ℂ] ℂ := s • ContinuousLinearMap.id ℂ ℂ

@[simp] private theorem scalar_apply (s x : ℂ) : scalar s x = s * x := rfl

private theorem scalar_form (s : ℝ) (x : ℂ) :
    (inner ℂ x (scalar s x)).re = s * ‖x‖ ^ 2 := by
  change (inner ℂ x ((s : ℂ) • x)).re = _
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
  change ((s : ℂ) * (‖x‖ : ℂ) ^ 2).re = _
  simp [pow_two, Complex.mul_re]

/-- A lower bound and an injective pencil between distinct domain and physical spaces
can leave some physical right-hand sides unsolved. -/
theorem complement_lower_bound_does_not_give_surjectivity :
    let j := inl ℂ ℂ ℂ
    let P := shift j (-j) 0
    (∀ x, ‖P x‖ = ‖x‖) ∧ Function.Injective P ∧ ¬ Function.Surjective P := by
  dsimp only
  have hP (x : ℂ) : shift (inl ℂ ℂ ℂ) (-inl ℂ ℂ ℂ) 0 x = (x, 0) := by simp
  refine ⟨fun x => ?_, fun x y h => ?_, fun hsurj => ?_⟩
  · rw [hP, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg x)]
  · rw [hP, hP] at h
    exact congrArg Prod.fst h
  · obtain ⟨x, hx⟩ := hsurj ((0 : ℂ), (1 : ℂ))
    rw [hP] at hx
    exact zero_ne_one (congrArg Prod.snd hx)

/-- Stable diagonal blocks with an arbitrarily large complement gap can still have a growing mode. -/
theorem stable_blocks_with_large_gap_can_be_unstable (c : ℝ) (hc : 0 < c) :
    let j := ContinuousLinearMap.id ℂ ℂ
    let H := scalar (- (c : ℂ))
    let A := scalar (-1)
    let B := scalar ((c : ℂ) + 1)
    let C := scalar 2
    (∀ x, (inner ℂ x (H x)).re = -c * ‖x‖ ^ 2) ∧
    (∀ x, (inner ℂ x (A x)).re = -‖x‖ ^ 2) ∧
    (∀ x, x ≠ 0 → (inner ℂ x (H x)).re < 0) ∧
    ¬ Function.Injective (blockPencil j H A B C 1) := by
  dsimp only
  refine ⟨fun x => ?_, fun x => ?_, fun x hx => ?_, fun hinj => ?_⟩
  · simpa using scalar_form (-c) x
  · simpa using scalar_form (-1) x
  · rw [show (inner ℂ x (scalar (-(c : ℂ)) x)).re = -c * ‖x‖ ^ 2 by simpa using scalar_form (-c) x]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hc) (pow_pos (norm_pos_iff.mpr hx) _)
  · have hzero : blockPencil (ContinuousLinearMap.id ℂ ℂ) (scalar (-(c : ℂ)))
        (scalar (-1)) (scalar ((c : ℂ) + 1)) (scalar 2) 1 ((1 : ℂ), (1 : ℂ)) = 0 := by
      rw [blockPencil_apply]
      norm_num [smul_eq_mul]
      ring
    have heq := hinj (hzero.trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.fst heq)

/-- An exact response at zero leaves a frequency-dependent term. Here both constant errors
vanish and the comparison is dissipative, yet the full pencil is singular at `z = 1`. -/
theorem zero_constant_defects_can_leave_growth :
    let j := ContinuousLinearMap.id ℂ ℂ
    let H := scalar (-1)
    let A := scalar 4
    let B := scalar 1
    let C := scalar (-6)
    let Y := scalar 1
    let T := scalar (-2)
    B + H.comp Y = 0 ∧ A + C.comp (j.comp Y) - T = 0 ∧
    (∀ x, (inner ℂ x (H x)).re = -‖x‖ ^ 2) ∧
    (∀ x, (inner ℂ x (T x)).re = -2 * ‖x‖ ^ 2) ∧
      ¬ Function.Injective (blockPencil j H A B C 1) := by
  dsimp only
  refine ⟨?_, ?_, fun x => ?_, fun x => ?_, fun hinj => ?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    simp
  · apply ContinuousLinearMap.ext
    intro x
    simp
    ring
  · simpa using scalar_form (-1) x
  · simpa using scalar_form (-2) x
  · have hzero : blockPencil (ContinuousLinearMap.id ℂ ℂ) (scalar (-1))
        (scalar 4) (scalar 1) (scalar (-6)) 1 ((2 : ℂ), (1 : ℂ)) = 0 := by
      rw [blockPencil_apply]
      norm_num [smul_eq_mul]
    have heq := hinj (hzero.trans (map_zero _).symm)
    exact two_ne_zero (congrArg Prod.fst heq)

end

end Navier.Stokes3Analytic.FiniteWaveResponse
