import Max.Fracture.FrozenPatchNoiselessProbeWidth

/-! # Physical reductions for one-update noisy heat designs

Squared-drive witnesses lift to finite signed patches. Upper bounds use
arbitrary admitted patches and the original raw-read error allowances.
-/

namespace Max.FrozenPatchOneUpdateModel

open FrozenPatchNoiselessProbeWidth
open scoped BigOperators

set_option autoImplicit false

noncomputable section

/-- Lift each squared drive to equally weighted opposite signed drives. -/
def radialPatch {ι : Type} [Fintype ι] (square weight : ι → ℝ) : Patch :=
  symmetricPatch (fun i => 1 - square i / 2) weight

theorem radialPatch_admitted {ι : Type} [Fintype ι] {d M : ℝ} (floor_pos : 0 < d)
    (square weight : ι → ℝ) (support : ∀ i, square i = 0 ∨ d^2 ≤ square i ∧ square i ≤ 1)
    (nonnegative : ∀ i, 0 ≤ weight i) (mass : ∑ i, weight i = M) :
    (radialPatch square weight).Admitted d M := by
  apply symmetric_admitted floor_pos _ _ _ nonnegative mass
  intro i
  rcases support i with zero | ⟨lower, upper⟩
  · left
    rw [zero, zero_div, sub_zero]
  · exact Or.inr ⟨by linarith, by linarith⟩

theorem radialPatch_heat {ι : Type} [Fintype ι] (square weight : ι → ℝ)
    (square_nonnegative : ∀ i, 0 ≤ square i) (nonnegative : ∀ i, 0 ≤ weight i)
    (t : ℕ) (v : ℝ) :
    (radialPatch square weight).heat t v =
      ∑ i, weight i * (1 - square i / 2)^t * (v^2 + square i) := by
  rw [radialPatch, symmetric_heat _ _ (fun i => by linarith [square_nonnegative i]) nonnegative,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

theorem radialPatch_lifetime {ι : Type} [Fintype ι] (square weight : ι → ℝ)
    (square_nonnegative : ∀ i, 0 ≤ square i) (nonnegative : ∀ i, 0 ≤ weight i) :
    (radialPatch square weight).lifetime = ∑ i, if square i = 0 then 0 else 2 * weight i := by
  rw [radialPatch, symmetric_lifetime _ _ (fun i => by linarith [square_nonnegative i]) nonnegative]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply propext
  constructor <;> intro h <;> linarith

/-- At one update, subtracting the inert baseline leaves a quadratic in squared drive. -/
theorem late_mean (P : Patch) (v : ℝ) :
    (P.heat 1 v + P.heat 1 (-v)) / 2 - P.mass * v^2 =
      ∑ i, P.weight i * ((P.drive i)^2 * (1 - v^2/2 - (P.drive i)^2/2)) := by
  rw [Patch.heat, Patch.heat, ← Finset.sum_add_distrib, Finset.sum_div,
    Patch.mass, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [pow_one, rate]
  ring

theorem mean_error {p q first second ε : ℝ} (h₁ : |first - p| ≤ ε) (h₂ : |second - q| ≤ ε) :
    |(first + second)/2 - (p + q)/2| ≤ ε := by
  obtain ⟨l₁, u₁⟩ := abs_le.mp h₁
  obtain ⟨l₂, u₂⟩ := abs_le.mp h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def estimate (M lower upper observed : ℝ) : ℝ :=
  M * (1 - lower / upper) + (2 / upper) * observed

/-- The bias uses the admitted support. The other debit uses the error of the derived scalar. -/
theorem estimate_error {P : Patch} {d M lower upper observed ε : ℝ} (floor : 0 < d)
    (admitted : P.Admitted d M) (kernel : ℝ → ℝ) (inert : kernel 0 = 0)
    (positive : 0 < lower) (ordered : lower ≤ upper)
    (bounds : ∀ z, d^2 ≤ z → z ≤ 1 → lower ≤ kernel z ∧ kernel z ≤ upper)
    (noise : |observed - ∑ i, P.weight i * kernel ((P.drive i)^2)| ≤ ε) :
    |estimate M lower upper observed - P.lifetime| ≤
      M * (1 - lower / upper) + 2*ε/upper := by
  let bias := 1 - lower / upper
  let gain := 2 / upper
  let signal := ∑ i, P.weight i * kernel ((P.drive i)^2)
  have upos := positive.trans_le ordered
  have hgain : 0 ≤ gain := div_nonneg (by norm_num) upos.le
  have hbias : 0 ≤ bias := sub_nonneg.mpr ((div_le_one upos).mpr ordered)
  have pointwise (x : ℝ) (hx : x = 0 ∨ d ≤ |x| ∧ |x| ≤ 1) :
      |bias + gain * kernel (x^2) - target x| ≤ bias := by
    rcases hx with rfl | ⟨lo, hi⟩
    · simp [target, inert, abs_of_nonneg hbias]
    · have nz : x ≠ 0 := by
        intro h
        subst x
        simp at lo
        exact floor.not_ge lo
      have hl : d^2 ≤ x^2 := sq_le_sq.mpr (by rwa [abs_of_pos floor])
      have hu : x^2 ≤ 1 := by
        simpa using (sq_le_sq.mpr (by simpa using hi) : x^2 ≤ (1 : ℝ)^2)
      obtain ⟨hmin, hmax⟩ := bounds (x^2) hl hu
      have low := mul_le_mul_of_nonneg_left hmin hgain
      have high := mul_le_mul_of_nonneg_left hmax hgain
      have low_eq : gain * lower = 2 * (lower/upper) := by dsimp [gain]; ring
      have high_eq : gain * upper = 2 := div_mul_cancel₀ _ upos.ne'
      rw [low_eq] at low
      rw [high_eq] at high
      rw [target, if_neg nz, abs_le]
      dsimp [bias]
      exact ⟨by linarith, by linarith⟩
  have bias_sum : estimate M lower upper signal - P.lifetime =
      ∑ i, P.weight i * (bias + gain * kernel ((P.drive i)^2) - target (P.drive i)) := by
    calc
      _ = ∑ i, (P.weight i * bias + gain * (P.weight i * kernel ((P.drive i)^2)) -
          P.weight i * target (P.drive i)) := by
        simp only [estimate, bias, gain, signal, ← admitted.1, Patch.mass, Patch.lifetime,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
      _ = _ := Finset.sum_congr rfl fun i _ => by ring
  have biasBound : |estimate M lower upper signal - P.lifetime| ≤ M * bias := by
    rw [bias_sum, ← admitted.1, Patch.mass, Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    have hweight := (admitted.2 i).1.le
    rw [abs_mul, abs_of_nonneg hweight]
    exact mul_le_mul_of_nonneg_left (pointwise _ (admitted.2 i).2) hweight
  calc
    |estimate M lower upper observed - P.lifetime| =
        |(estimate M lower upper signal - P.lifetime) + gain * (observed - signal)| := by
      congr 1
      unfold estimate gain
      ring
    _ ≤ |estimate M lower upper signal - P.lifetime| + |gain * (observed - signal)| :=
      abs_add_le ..
    _ ≤ M * bias + gain * ε := by
      rw [abs_mul, abs_of_nonneg hgain]
      exact add_le_add biasBound (mul_le_mul_of_nonneg_left noise hgain)
    _ = M * (1 - lower/upper) + 2*ε/upper := by dsimp [bias, gain]; ring

theorem constant_error {P : Patch} {d M : ℝ} (admitted : P.Admitted d M) :
    |M - P.lifetime| ≤ M := by
  have nonnegative : 0 ≤ P.lifetime := Finset.sum_nonneg fun i _ =>
    mul_nonneg (admitted.2 i).1.le (by unfold target; split <;> norm_num)
  have upper : P.lifetime ≤ 2*M := by
    rw [← admitted.1, Patch.mass, Finset.mul_sum, Patch.lifetime]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ (admitted.2 i).1.le
    unfold target
    split <;> norm_num
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end

end Max.FrozenPatchOneUpdateModel
