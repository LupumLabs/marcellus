import Navier.UnitSignCapture.Arithmetic

/-! The certified product `u^α (1 − u)^β s² h` of the emitted kernel. -/

namespace Navier.UnitSignCapture

open Aeneas Aeneas.Std Result WP ControlFlow NavierUnitSignCapture Polynomial

set_option autoImplicit false

private theorem tail_split (right : Words) {j : ℕ} (inside : j < 33) :
    ∑ i ∈ Finset.Ico j 33, C (coef right i) * X ^ i =
      C (coef right j) * X ^ j + ∑ i ∈ Finset.Ico (j + 1) 33, C (coef right i) * X ^ i :=
  Finset.sum_eq_sum_Ico_succ_bot inside _

theorem toPoly_eq_sum_Ico (a : Words) :
    toPoly a = ∑ i ∈ Finset.Ico 0 33, C (coef a i) * X ^ i := by
  rw [toPoly, Finset.range_eq_Ico]

/-- Horner's rule over the right operand multiplies exactly. -/
theorem convolve_spec (left right : Words) :
    kernel.convolve left right ⦃ out => ∀ r, out = some r →
      toPoly r = toPoly left * toPoly right ⦄ := by
  unfold kernel.convolve kernel.convolve_loop
  simp only [N_eq]
  apply loop.spec_decr_nat
    (measure := fun state : Words × Usize => state.2.val)
    (inv := fun state : Words × Usize => state.2.val ≤ 33 ∧
      toPoly state.1 * X ^ state.2.val =
        toPoly left * ∑ i ∈ Finset.Ico state.2.val 33, C (coef right i) * X ^ i)
  · rintro ⟨acc, j⟩ ⟨bounded, invariant⟩
    dsimp only at bounded invariant
    simp only [kernel.convolve_loop.body]
    by_cases running : j > 0#usize
    · rw [if_pos running]
      have positive : 0 < j.val := by scalar_tac
      obtain ⟨previous, previousCall, previousVal⟩ := spec_imp_exists
        (Usize.sub_spec (x := j) (y := 1#usize) (by scalar_tac))
      have previousIs : previous.val + 1 = j.val := by scalar_tac
      have inside : previous.val < 33 := by omega
      obtain ⟨c, read, cVal⟩ := read_words right previous inside
      simp only [previousCall, read, bind_tc_ok]
      obtain ⟨o, stepCall, stepPost⟩ := spec_imp_exists
        (step_spec acc kernel.ZERO kernel.ONE c left)
      rw [stepCall, bind_tc_ok]
      cases o with
      | none => simp
      | some next =>
        simp only [spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [stepPost next rfl, tail_split right inside, previousIs, mul_add (toPoly left),
          ← invariant, ← previousIs, cVal]
        simp only [wval_ZERO, wval_ONE, map_zero, map_one, pow_succ]
        ring
    · rw [if_neg running]
      simp only [spec_ok]
      intro r same
      cases same
      have finished : j.val = 0 := by scalar_tac
      rw [finished, pow_zero, mul_one] at invariant
      rw [invariant, ← toPoly_eq_sum_Ico]
  · exact ⟨by simp, by simp [toPoly_repeat]⟩

/-- Repeated `step` calls multiply by a power of one linear factor. -/
theorem power_spec (poly : Words) (low high : kernel.Word) (times : Usize) :
    kernel.power poly low high times ⦃ out => ∀ r, out = some r →
      toPoly r = toPoly poly * (C (wval low) + C (wval high) * X) ^ times.val ⦄ := by
  unfold kernel.power kernel.power_loop
  apply loop.spec_decr_nat
    (measure := fun state : Words × Usize => times.val - state.2.val)
    (inv := fun state : Words × Usize => state.2.val ≤ times.val ∧
      toPoly state.1 = toPoly poly * (C (wval low) + C (wval high) * X) ^ state.2.val)
  · rintro ⟨acc, m⟩ ⟨bounded, invariant⟩
    dsimp only at bounded invariant
    simp only [kernel.power_loop.body]
    by_cases running : m < times
    · rw [if_pos running]
      have below : m.val < times.val := by scalar_tac
      obtain ⟨o, stepCall, stepPost⟩ := spec_imp_exists
        (step_spec acc low high kernel.ZERO (Array.repeat 33#usize kernel.ZERO))
      rw [stepCall, bind_tc_ok]
      cases o with
      | none => simp
      | some next =>
        obtain ⟨nextM, nextCall, nextVal⟩ := spec_imp_exists
          (Usize.add_spec (x := m) (y := 1#usize) (by scalar_tac))
        have nextIs : nextM.val = m.val + 1 := by scalar_tac
        simp only [nextCall, bind_tc_ok, spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [stepPost next rfl, invariant, nextIs, toPoly_repeat, pow_succ]
        simp only [wval_ZERO, map_zero, zero_mul, add_zero]
        ring
    · rw [if_neg running]
      simp only [spec_ok]
      intro r same
      cases same
      have finished : m.val = times.val := by scalar_tac
      rw [invariant, finished]
  · exact ⟨by simp, by simp⟩

/-- The certified product, exactly. -/
theorem product_spec (root factor : Words) (left right : Usize) :
    kernel.product root factor left right ⦃ out => ∀ r, out = some r →
      toPoly r = toPoly root ^ 2 * toPoly factor * (1 - X) ^ right.val * X ^ left.val ⦄ := by
  unfold kernel.product
  obtain ⟨o, call, post⟩ := spec_imp_exists (convolve_spec root root)
  rw [call, bind_tc_ok]
  cases o with
  | none => simp
  | some square =>
    obtain ⟨o, call, post'⟩ := spec_imp_exists (convolve_spec square factor)
    simp only [call, bind_tc_ok]
    cases o with
    | none => simp
    | some core =>
      obtain ⟨o, call, post''⟩ := spec_imp_exists
        (power_spec core kernel.ONE kernel.MINUS_ONE right)
      simp only [call, bind_tc_ok]
      cases o with
      | none => simp
      | some shifted =>
        apply spec_mono (power_spec shifted kernel.ZERO kernel.ONE left)
        intro out final r same
        rw [final r same, post'' shifted rfl, post' core rfl, post square rfl]
        simp only [wval_ZERO, wval_ONE, wval_MINUS_ONE, map_zero, map_one, map_neg]
        ring

end Navier.UnitSignCapture
