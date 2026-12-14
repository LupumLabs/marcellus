import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate.Geometry
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate.Native

/-! The physical Legendre Gram matrix on the five intact cells, at every order. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate

open Matrix MeasureTheory RectangularSweep PhysicalRTk
open RectangularSweep.Reflection (square)
open FrozenTrace (Square)

private noncomputable def normEntry (n m : ℕ) : ℝ := if n = m then 1 / (2 * n + 1) else 0

private theorem integral_mode_mul (n m : ℕ) :
    (∫ x in (0 : ℝ)..1, mode n x * mode m x) = normEntry n m := by
  let p := legendre n * legendre m
  have hreflect := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
    (fun x => (p.map (algebraMap ℚ ℝ)).eval x) 1
  simp only [sub_self, sub_zero] at hreflect
  rw [Navier.Semantics.FreeSurfacePolynomial.integral_eval] at hreflect
  have h : (∫ x in (0 : ℝ)..1, mode n x * mode m x) =
      (Navier.Semantics.FreeSurfacePolynomial.moment p : ℝ) := by
    simpa [p, mode] using hreflect
  rw [h]
  dsimp only [p, normEntry]
  rcases lt_trichotomy n m with h | rfl | h
  · rw [mul_comm, shiftedLegendre_orthogonal m _ (by simpa using h), if_neg h.ne]
    simp
  · rw [if_pos rfl, shiftedLegendre_norm]
    push_cast
    rfl
  · rw [shiftedLegendre_orthogonal n _ (by simpa using h), if_neg h.ne']
    simp

private theorem integral_local_modes (n m : ℕ) (a h : ℝ) (hpos : 0 < h) :
    (∫ x in a..a + h, mode n ((x - a) / h) * mode m ((x - a) / h)) = h * normEntry n m := by
  let f := fun x => mode n x * mode m x
  change (∫ x in a..a + h, f ((x - a) / h)) = _
  rw [intervalIntegral.integral_comp_sub_right (fun x => f (x / h)) a,
    sub_self, add_sub_cancel_left, intervalIntegral.integral_comp_div f hpos.ne',
    zero_div, div_self hpos.ne', smul_eq_mul]
  exact congrArg (h * ·) (integral_mode_mul n m)

private theorem cell_integral {k : ℕ} (c : Cell) (d e : Component k) :
    (∫ z in (square c).cell, inner ℝ (cellMode c d z) (cellMode c e z)) =
      (square c).side ^ 2 * normEntry (degrees d).1 (degrees e).1 *
      normEntry (degrees d).2 (degrees e).2 * inner ℝ (componentAxis d) (componentAxis e) := by
  let f := fun x => mode (degrees d).1 ((x - (square c).left) / (square c).side) *
    mode (degrees e).1 ((x - (square c).left) / (square c).side)
  let g := fun y => mode (degrees d).2 ((y - (square c).bottom) / (square c).side) *
    mode (degrees e).2 ((y - (square c).bottom) / (square c).side)
  have hpoint (z : ℂ) : inner ℝ (cellMode c d z) (cellMode c e z) =
      f z.re * g z.im * inner ℝ (componentAxis d) (componentAxis e) := by
    simp only [cellMode, real_inner_smul_left, real_inner_smul_right, f, g]
    ring
  simp_rw [hpoint]
  rw [integral_mul_const, (square c).integral_separated f g]
  dsimp [f, g, Square.right, Square.top]
  rw [integral_local_modes _ _ _ _ (square c).side_pos,
    integral_local_modes _ _ _ _ (square c).side_pos]
  ring

private theorem same_cell_inner {k : ℕ} (c : Cell) (d e : Component k) :
    inner ℝ (basisField (c, d)) (basisField (c, e)) =
      (square c).side ^ 2 * normEntry (degrees d).1 (degrees e).1 *
      normEntry (degrees d).2 (degrees e).2 * inner ℝ (componentAxis d) (componentAxis e) := by
  rw [PiLp.inner_apply, Finset.sum_eq_single c]
  · rw [← cell_integral, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [basisField_on_cell (c, d), basisField_on_cell (c, e)] with z hd he
    rw [hd, he]
  · intro i _ hi
    rw [basisField_off_cell _ hi, inner_zero_left]
  · simp

/-- Tensor orthogonality and both physical side factors determine every Gram entry. -/
theorem basisField_gram {k : ℕ} (s t : Slot k) :
    inner ℝ (basisField s) (basisField t) = if s = t then (slotMass s : ℝ) else 0 := by
  rcases s with ⟨c, d⟩
  rcases t with ⟨c', e⟩
  by_cases hc : c = c'
  · subst c'
    rw [same_cell_inner]
    have harea : (square c).side ^ 2 = if c = 0 then 1 else 1 / 4 := by
      fin_cases c <;> norm_num [square]
    rw [harea]
    rcases d with ⟨i, j⟩ | ⟨i, j⟩ <;> rcases e with ⟨p, q⟩ | ⟨p, q⟩ <;>
      simp [degrees, normEntry, slotMass, componentAxis, Complex.inner, apply_ite]
    all_goals
      by_cases hi : i = p <;> by_cases hj : j = q <;> by_cases hc : c = 0 <;>
        have hi' : (i.val = p.val) ↔ i = p := Fin.val_inj <;>
        have hj' : (j.val = q.val) ↔ j = q := Fin.val_inj <;>
        simp_all [div_eq_mul_inv, _root_.mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]
  · rw [if_neg (fun h => hc (congrArg Prod.fst h)), PiLp.inner_apply]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i = c
    · subst i
      rw [basisField_off_cell (c', e) hc, inner_zero_right]
    · rw [basisField_off_cell (c, d) hi, inner_zero_left]

/-- Exact diagonal mass of real coefficient vectors in the actual broken L² metric. -/
theorem evaluate_inner {k : ℕ} (x y : Slot k → ℝ) :
    inner ℝ (evaluate k x) (evaluate k y) =
      massPair (fun j => (slotMass j : ℝ)) x y := by
  simp only [evaluate, Fintype.linearCombination_apply, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, basisField_gram, massPair, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_ite, mul_comm, mul_left_comm]

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate
