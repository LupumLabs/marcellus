import Navier.Analysis.HallStencilLive

/-!
# Raising the rate of a physical Hall law

Moving toward the scalar storage preserves the radius and the open window.
At the inverse rate ratio the skew term is unchanged, while the penalty
shrinks quadratically. This needs no Fourier or translation hypothesis.
-/

namespace Navier.Analysis.Hall.Stencil

open Matrix

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {A : Matrix (Site n) (Site n) ℝ} {R : ℕ} {l m : ℝ}

theorem generator_skew (X : Site n → ℝ) : X ⬝ᵥ generator X = 0 := by
  have skew (a b : ZMod n → ℝ) : a ⬝ᵥ (C n *ᵥ b) = -(b ⬝ᵥ (C n *ᵥ a)) := by
    rw [← dotProduct_transpose_mulVec, C_transpose, neg_mulVec, dotProduct_neg]
  have sym (a b : ZMod n → ℝ) : a ⬝ᵥ (H n *ᵥ b) = b ⬝ᵥ (H n *ᵥ a) := by
    rw [← dotProduct_transpose_mulVec, H_transpose, dotProduct_comm]
  rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four]
  change field X 0 ⬝ᵥ (C n *ᵥ field X 1 - H n *ᵥ field X 2) +
    field X 1 ⬝ᵥ (C n *ᵥ field X 0) +
    field X 2 ⬝ᵥ (C n *ᵥ field X 3 + H n *ᵥ field X 0) +
    field X 3 ⬝ᵥ (C n *ᵥ field X 2) = 0
  rw [dotProduct_sub, dotProduct_add, skew (field X 0), skew (field X 2), sym (field X 0)]
  ring

def rescale (t : ℝ) (A : Matrix (Site n) (Site n) ℝ) :=
  t • A + ((1 - t) * (6 / 5)) • (1 : Matrix (Site n) (Site n) ℝ)

omit [NeZero n] in
theorem Supported.rescale (h : Supported A R) (t : ℝ) : Supported (rescale t A) R := by
  intro i j far
  have ne : i ≠ j := by
    rintro rfl
    simp [distance] at far
  simp [Stencil.rescale, h i j far, Matrix.one_apply_ne ne]

private theorem action (A : Matrix (Site n) (Site n) ℝ) (X : Site n → ℝ) (t : ℝ) :
    rescale t A *ᵥ X = t • (A *ᵥ X) + ((1 - t) * (6 / 5)) • X := by
  rw [rescale, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec]

private theorem square {ι : Type*} [Fintype ι] (y : ι → ℝ) : 0 ≤ y ⬝ᵥ y :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem physical_le_rescale (A : Matrix (Site n) (Site n) ℝ) (X : Site n → ℝ)
    {t : ℝ} (pos : 0 ≤ t) (cap : t ≤ 1) (rate : m * t = l) :
    physical l A X ≤ physical m (rescale t A) X := by
  let Y := A *ᵥ X - (6 / 5 : ℝ) • X
  have err : rescale t A *ᵥ X - (6 / 5 : ℝ) • X = t • Y := by
    rw [action]
    unfold Y
    module
  have side (i) : field (t • Y) i = t • field Y i := rfl
  have pay := mul_nonneg (sub_nonneg.mpr (pow_le_one₀ pos cap (n := 2)))
    (add_nonneg (square (field Y 2)) (square (field Y 3)))
  subst l
  unfold physical
  dsimp only
  rw [err, side, side, action, add_dotProduct, smul_dotProduct, smul_dotProduct, generator_skew]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  unfold Y at pay ⊢
  linarith only [pay]

theorem Strict.raise (h : Strict l A) (hl : 0 < l) (le : l ≤ m) :
    Strict m (rescale (l / m) A) := by
  have hm := hl.trans_le le
  let t := l / m
  have pos : 0 < t := div_pos hl hm
  have cap : t ≤ 1 := (div_le_one hm).mpr le
  refine ⟨by rw [rescale, transpose_add, transpose_smul, transpose_smul, h.1, transpose_one],
    ?_, ?_⟩
  · intro X hx r e he
    rw [action]
    simp only [field, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ite_add_zero,
      ← mul_ite_zero, Finset.sum_add_distrib, ← Finset.mul_sum]
    have ha := h.2.1 X hx r e he
    have hb := hx r e he
    unfold field at ha hb
    rw [ha, hb, mul_zero, mul_zero, add_zero]
  · intro X hx nz
    obtain ⟨p, lo, hi⟩ := h.2.2 X hx nz
    refine ⟨p.trans_le (physical_le_rescale A X pos.le cap (mul_div_cancel₀ l hm.ne')), ?_⟩
    change _ < X ⬝ᵥ (rescale t A *ᵥ X) ∧ X ⬝ᵥ (rescale t A *ᵥ X) < _
    rw [action, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have extra := mul_nonneg (sub_nonneg.mpr cap) (square X)
    constructor
    · linarith only [mul_lt_mul_of_pos_left lo pos, extra]
    · linarith only [mul_lt_mul_of_pos_left hi pos, extra]

end
end Navier.Analysis.Hall.Stencil

/-- info: 'Navier.Analysis.Hall.Stencil.generator_skew' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Stencil.generator_skew

/-- info: 'Navier.Analysis.Hall.Stencil.Supported.rescale' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Stencil.Supported.rescale

/-- info: 'Navier.Analysis.Hall.Stencil.physical_le_rescale' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Stencil.physical_le_rescale

/-- info: 'Navier.Analysis.Hall.Stencil.Strict.raise' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Stencil.Strict.raise
