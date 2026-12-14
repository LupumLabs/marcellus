import Navier.CyclicTail.Shell
import Navier.CyclicTail.Capture.Slab
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Propagate primal and adjoint energy, retaining the lost layer in both directions. -/

namespace Navier.CyclicTail.Lattice

open scoped InnerProductSpace
open ContinuousLinearMap NavierCyclicTailCapture hom_poly.cyclic

set_option autoImplicit false

noncomputable section

/-- The adjoint pays the denominator on the outer face of the cut. -/
theorem slab_adjoint_step_sq (i : Fin 3) (n : ℕ) (y : Lattice)
    (h : ⟪adjoint operator y, slab i (n + 2) y⟫_ℝ = 0) :
    (1 + ((817 / 2500 : ℝ) * (n + 2)) ^ 2) * ‖slab i (n + 2) y‖ ^ 2 ≤
      ‖slab i (n + 1) y‖ ^ 2 := by
  let z := slab i (n + 2) y
  let v := operator z
  let b := slab i (n + 1) y - z
  have hv : ⟪v, y⟫_ℝ = 0 := by rw [real_inner_comm, ← adjoint_inner_left]; exact h
  have hb : ⟪v - slab i (n + 2) v, b⟫_ℝ = -⟪v, z⟫_ℝ := by
    have zero : slab i (n + 2) b = 0 := by
      unfold b z
      rw [map_sub, slab_idem]
      apply sub_eq_zero.mpr
      apply lp.ext
      funext k
      simp only [slab_apply]
      split_ifs <;> first | rfl | omega
    rw [inner_sub_left, slab_inner, zero, inner_zero_right, sub_zero]
    unfold b
    rw [inner_sub_right, ← slab_inner,
      show slab i (n + 1) v = v from slab_reverse_support i n y, hv, zero_sub]
  have bound : 4902 / 10000 * ‖z‖ ^ 2 ≤ ‖v - slab i (n + 2) v‖ * ‖b‖ := by
    have hh := abs_real_inner_le_norm (v - slab i (n + 2) v) b
    rw [hb, abs_neg] at hh
    exact (floor z).trans ((le_abs_self _).trans hh)
  have step : (4902 / 10000 : ℝ) * (n + 2) * ‖z‖ ≤ 3 / 2 * ‖b‖ := by
    by_cases hz : z = 0
    · rw [hz, norm_zero, mul_zero]
      positivity
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
    have cross : ((n : ℝ) + 2) * ‖v - slab i (n + 2) v‖ ≤ 3 / 2 * ‖z‖ :=
      slab_reverse i n y
    linarith only [mul_le_mul_of_nonneg_left bound (show 0 ≤ (n : ℝ) + 2 by positivity),
      mul_le_mul_of_nonneg_right cross (norm_nonneg b)]
  have sq := pow_le_pow_left₀ (by positivity) step 2
  rw [mul_pow (3 / 2 : ℝ), show ‖b‖ ^ 2 = _ from slab_diff_sq i (n+1) y] at sq
  unfold z at sq
  linarith only [sq]

def equation : SlabEquation → Lattice →L[ℝ] Lattice
  | .Primal => operator
  | .Adjoint => adjoint operator

def loss (e : SlabEquation) (r : ℕ) : ℝ := 1 + (817 / 2500 * face e r) ^ 2

theorem step (e : SlabEquation) (i : Fin 3) (r : ℕ) (x : Lattice)
    (h : ⟪equation e x, slab i (r + 1) x⟫_ℝ = 0) :
    loss e r * ‖slab i (r + 1) x‖ ^ 2 ≤ ‖slab i r x‖ ^ 2 := by
  cases r with
  | zero =>
    simp only [loss, face, Nat.cast_zero, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, one_mul]
    exact sub_nonneg.mp ((slab_diff_sq i 0 x) ▸ sq_nonneg _)
  | succ n =>
    cases e
    · simpa [loss, face] using slab_step_sq i n x h
    · simpa [loss, face] using slab_adjoint_step_sq i n x h

/-- The only side condition on forcing is energy orthogonality. This also covers
a finite Galerkin solve with an outgoing residual. -/
theorem slab_energy_sound (e : SlabEquation) (i : Fin 3) (r : Aeneas.Std.U16)
    (a : Aeneas.Std.U64) (x : Lattice) {grid : ℝ} (hg : 0 ≤ grid)
    (ha : ‖slab i r.val x‖ ^ 2 ≤ grid * a.val)
    (h : ⟪equation e x, slab i (r.val + 1) x⟫_ℝ = 0) :
    ∃ b, slab_energy_step e r a = .ok b ∧
      ‖slab i (r.val + 1) x‖ ^ 2 ≤ grid * b.val := by
  obtain ⟨b, run, hb⟩ := slab_energy_exact e r a
  refine ⟨b, run, ?_⟩
  have hr : (6250000 : ℝ) * a.val ≤ (6250000 + (817 * (face e r.val : ℝ)) ^ 2) * b.val := by
    exact_mod_cast (hb _).mp le_rfl
  apply le_of_mul_le_mul_left _ (show 0 < loss e r.val by unfold loss; positivity)
  refine ((step e i r.val x h).trans ha).trans ?_
  unfold loss
  linarith only [mul_le_mul_of_nonneg_left hr hg]

/-- Product of the reciprocal energy ratios from radius `r` through `r + d`. -/
def attenuation (e : SlabEquation) (r d : ℕ) : ℝ :=
  ∏ j ∈ Finset.range d, loss e (r + j)

theorem attenuation_pos (e : SlabEquation) (r d : ℕ) : 0 < attenuation e r d :=
  Finset.prod_pos fun _ _ => by unfold loss; positivity

theorem propagate (e : SlabEquation) (i : Fin 3) (r d : ℕ) (x : Lattice)
    (h : ∀ j, r < j → j ≤ r + d → ⟪equation e x, slab i j x⟫_ℝ = 0) :
    attenuation e r d * ‖slab i (r + d) x‖ ^ 2 ≤ ‖slab i r x‖ ^ 2 := by
  induction d with
  | zero => simp [attenuation]
  | succ d ih =>
    rw [attenuation, Finset.prod_range_succ, mul_assoc, ← Nat.add_assoc]
    exact (mul_le_mul_of_nonneg_left (step e i (r + d) x (h _ (by omega) (by omega)))
      (attenuation_pos e r d).le).trans (ih fun j hj hj' => h j hj (by omega))

end

end Navier.CyclicTail.Lattice

/-- info: 'Navier.CyclicTail.Lattice.slab_energy_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.slab_energy_sound
