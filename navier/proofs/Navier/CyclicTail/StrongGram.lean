import Navier.CyclicTail.StrongTest

/-! §4. The retained Gram uses the whole output and pays for exterior inputs. -/

namespace Navier.CyclicTail.Lattice.StrongGram

open scoped InnerProductSpace
open ContinuousLinearMap

set_option autoImplicit false

noncomputable section

variable {n : ℕ} {H : Lattice →L[ℝ] Lattice} {s d : ℝ}

/-- The shift by s² vanishes from the cross block since the input is retained. -/
def Corrected (n : ℕ) (H : Lattice →L[ℝ] Lattice) (s d : ℝ) : Prop :=
  ∀ p, exterior n p = 0 →
    s ^ 2 * ‖p‖ ^ 2 + ‖exterior n (adjoint H (H p))‖ ^ 2 / d ≤ ‖H p‖ ^ 2

theorem Corrected.lower (h : Corrected n H s d) (hd : 0 < d)
    (outside : ∀ q, exterior n q = q → (s ^ 2 + d) * ‖q‖ ^ 2 ≤ ‖H q‖ ^ 2)
    (x : Lattice) : s * ‖x‖ ≤ ‖H x‖ := by
  let p := inside n x
  let q := exterior n x
  let b := exterior n (adjoint H (H p))
  have hp : exterior n p = 0 := by simp [p, inside, exterior_idem]
  have hq : exterior n q = q := exterior_idem _ _
  have cross : ⟪H p, H q⟫_ℝ = ⟪b, q⟫_ℝ := by
    unfold b
    rw [exterior_inner, hq, adjoint_inner_left]
  have charge : -(2 * ⟪b, q⟫_ℝ) - d * ‖q‖ ^ 2 ≤ ‖b‖ ^ 2 / d := by
    rw [le_div_iff₀ hd]
    have sq := sq_nonneg ‖b + d • q‖
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hd.le, real_inner_smul_right] at sq
    linarith only [sq]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, ← show p + q = x from sub_add_cancel _ _, map_add, norm_add_sq_real,
    norm_add_sq_real, real_inner_comm q p, supported_inner hq hp, cross]
  linarith only [h p hp, outside q hq, charge]

theorem six_exterior (q : Lattice) (hq : exterior 5 q = q) :
    ((787 / 1000 : ℝ) ^ 2 + 28203 / 200000) * ‖q‖ ^ 2 ≤ ‖operator q‖ ^ 2 := by
  have e := StrongTest.exterior_floor (a := 6) (by norm_num) q hq
  rw [amplitude_six, show (1 - 6 * (16 / 750) : ℝ) = 109 / 125 by norm_num] at e
  have b : 109 / 125 * ‖q‖ ≤ ‖operator q‖ := by
    simpa only [div_one] using StrongTest.lower_of_floor (H := operator)
      (R := ContinuousLinearMap.id ℝ Lattice) (α := 109 / 125) norm_id_le zero_lt_one q e
  rw [show (787 / 1000 : ℝ) ^ 2 + 28203 / 200000 = (109 / 125) ^ 2 by norm_num, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) b _

theorem six_lower (h : Corrected 5 operator (787 / 1000) (28203 / 200000)) (x : Lattice) :
    787 / 1000 * ‖x‖ ≤ ‖operator x‖ :=
  h.lower (by norm_num) six_exterior x

/-- The existing energy certificate gives surjectivity independently of the Gram test. -/
theorem six_inverse (h : Corrected 5 operator (787 / 1000) (28203 / 200000)) :
    ∃ A : Lattice ≃L[ℝ] Lattice, A.toContinuousLinearMap = operator ∧
      ‖A.symm.toContinuousLinearMap‖ ≤ 1000 / 787 := by
  obtain ⟨A, hA, _⟩ := five_inverse
  refine ⟨A, hA, opNorm_le_bound _ (by norm_num) fun y => ?_⟩
  have b := six_lower h (A.symm y)
  rw [← hA, ContinuousLinearEquiv.coe_coe, A.apply_symm_apply] at b
  change ‖A.symm y‖ ≤ _
  linarith only [b]

/-- A shear from mode five to mode six preserves every exterior vector and
expands retained inputs weakly. An exterior input cancels its outgoing component. -/
theorem retained_only_fails :
    ∃ H : Lattice →L[ℝ] Lattice,
      (∀ p, exterior 5 p = 0 → ‖p‖ ^ 2 ≤ ‖H p‖ ^ 2) ∧
      (∀ q, exterior 5 q = q → H q = q) ∧
      ∃ x, ‖H x‖ ^ 2 < (3 / 5 : ℝ) ^ 2 * ‖x‖ ^ 2 := by
  let e : Vec := EuclideanSpace.single 2 1
  let u : Lattice := lp.single 2 ![5, 0, 0] e
  let v : Lattice := lp.single 2 ![6, 0, 0] e
  have hu : exterior 5 u = 0 := by
    refine lp.ext (funext fun k => ?_)
    rw [exterior_apply]
    by_cases h : k = ![5, 0, 0]
    · subst k
      exact if_neg (by decide)
    · simp [u, Pi.single_eq_of_ne h]
  have hv : exterior 5 v = v := by
    refine lp.ext (funext fun k => ?_)
    rw [exterior_apply]
    by_cases h : k = ![6, 0, 0]
    · subst k
      exact if_pos (by decide)
    · simp [v, Pi.single_eq_of_ne h]
  let H := ContinuousLinearMap.id ℝ Lattice + (innerSL ℝ u).smulRight ((2 : ℝ) • v)
  have act (x : Lattice) : H x = x + ⟪u, x⟫_ℝ • (2 : ℝ) • v := rfl
  have orth : ⟪u, v⟫_ℝ = 0 := (real_inner_comm _ _).trans (supported_inner hv hu)
  refine ⟨H, ?_, ?_, u - (2 : ℝ) • v, ?_⟩
  · intro p hp
    rw [act, norm_add_sq_real, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm v p, supported_inner hv hp]
    simp
  · intro q hq
    rw [act, real_inner_comm q u, supported_inner hq hu, zero_smul, add_zero]
  · have hn (k : Wave) : ‖(lp.single 2 k e : Lattice)‖ = 1 := by
      unfold e
      rw [lp.norm_single (by norm_num), PiLp.norm_single, norm_one]
    have un : ‖u‖ = 1 := hn _
    have vn : ‖v‖ = 1 := hn _
    rw [act, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_smul_right, orth,
      mul_zero, sub_zero, un, one_pow, one_smul, sub_add_cancel, un, norm_sub_sq_real,
      real_inner_smul_right, orth, norm_smul, un, vn]
    norm_num

end

end Navier.CyclicTail.Lattice.StrongGram

/-- info: 'Navier.CyclicTail.Lattice.StrongGram.six_inverse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.StrongGram.six_inverse

/-- info: 'Navier.CyclicTail.Lattice.StrongGram.retained_only_fails' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.StrongGram.retained_only_fails
