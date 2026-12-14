import Navier.CyclicTail.Capture.Return
import Navier.CyclicTail.HybridBlock

/-! A cube-three readout from an inexact solve with long-range couplings. -/

namespace Navier.CyclicTail.Lattice

open Aeneas Aeneas.Std NavierCyclicTailCapture hom_poly.cyclic hom_poly.kernel

set_option autoImplicit false

noncomputable section

private theorem reference_dual :
    3 * (25 / 16 : ℝ) ^ 2 ≤ attenuation .Adjoint 3 17 * (2921448 / 10 ^ 16 * (25 / 16)) ^ 2 := by
  norm_num [attenuation, Finset.prod_range_succ, loss, face]

private theorem residual_budget (r : Cube20Residual) (e t : U64)
    (run : check_cube20_return r e t = Result.ok HomStatus.Ok) :
    (e.val : ℝ) / 10 ^ 16 < 16 / 25 ∧
    (r.retained.val : ℝ) + r.assembly.val +
      (2921448 / 10 ^ 16 + (e.val : ℝ) / 10 ^ 16 * (25 / 16)) * r.outgoing.val ≤
      (16 / 25 - (e.val : ℝ) / 10 ^ 16) * t.val := by
  obtain ⟨he, hb⟩ := (check_cube20_return_iff r e t).mp run
  have he' : (e.val : ℝ) < 6400000000000000 := by exact_mod_cast he
  have hb' := (Nat.cast_le (α := ℝ)).mpr hb
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub he.le] at hb'
  push_cast at hb'
  constructor
  · linarith only [he']
  · linarith only [hb']

private theorem price {V : Type*} [NormedAddCommGroup V]
    (r : Cube20Residual) (e t : U64)
    (run : check_cube20_return r e t = Result.ok HomStatus.Ok)
    {grid : ℝ} (hg : 0 < grid) {retained measured : V} {outgoing : ℝ}
    (hr : ‖measured‖ ≤ grid * r.retained.val)
    (ha : ‖retained - measured‖ ≤ grid * r.assembly.val)
    (ho₀ : 0 ≤ outgoing) (ho : outgoing ≤ grid * r.outgoing.val) :
    let η := (e.val : ℝ) / 10 ^ 16
    let γ := 16 / 25 - η
    let D : ℝ := 2921448 / 10 ^ 16 * (25 / 16)
    ‖retained‖ / γ + (D + η * (25 / 16) / γ) * outgoing ≤ grid * t.val := by
  intro η γ D
  obtain ⟨he, hb⟩ := residual_budget r e t run
  have hγ : 0 < γ := sub_pos.mpr he
  have hi : ‖retained‖ ≤ grid * ((r.retained.val : ℝ) + r.assembly.val) := by
    rw [← sub_add_cancel retained measured, add_comm (retained - measured), mul_add]
    exact (norm_add_le _ _).trans (add_le_add hr ha)
  have hη : 0 ≤ η := by unfold η; positivity
  have cross : (D + η * (25 / 16) / γ) * γ ≤ 2921448 / 10 ^ 16 + η * (25 / 16) := by
    rw [add_mul, div_mul_cancel₀ _ hγ.ne']
    unfold D γ
    linarith only [hη]
  apply le_of_mul_le_mul_right _ hγ
  rw [add_mul, div_mul_cancel₀ _ hγ.ne', mul_right_comm _ outgoing]
  exact (add_le_add hi (mul_le_mul cross ho ho₀ (by positivity))).trans
    (by unfold γ η; linarith only [mul_le_mul_of_nonneg_left hb hg.le])

/-- The measured retained residual may use a surrogate. Its discrepancy and
the complete outgoing residual must refer to the true perturbed equation. -/
theorem cube20_return_sound (r : Cube20Residual) (e t : U64)
    (run : check_cube20_return r e t = Result.ok HomStatus.Ok)
    {grid : ℝ} (hg : 0 < grid) (E : Lattice →L[ℝ] Lattice)
    (hE : ‖E‖ ≤ (e.val : ℝ) / 10 ^ 16) (f x w measured : Lattice)
    (hx : (operator + E) x = f)
    (hr : ‖measured‖ ≤ grid * r.retained.val)
    (ha : ‖inside 20 ((operator + E) w - f) - measured‖ ≤ grid * r.assembly.val)
    (ho : ‖exterior 20 ((operator + E) w - f)‖ ≤ grid * r.outgoing.val) :
    ‖inside 3 (w - x)‖ ≤ grid * t.val := by
  have he := (residual_budget r e t run).1
  exact (hybrid_error 3 16 E hE he (by norm_num) reference_dual f x w hx).trans
    (price r e t run hg hr ha (norm_nonneg _) ho)

/-- For a family of right-hand sides, bind the three measurements to
operator norms on the same input space. -/
theorem cube20_block_sound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (r : Cube20Residual) (e t : U64)
    (run : check_cube20_return r e t = Result.ok HomStatus.Ok)
    {grid : ℝ} (hg : 0 < grid) (E : Lattice →L[ℝ] Lattice)
    (hE : ‖E‖ ≤ (e.val : ℝ) / 10 ^ 16) (F X W measured : V →L[ℝ] Lattice)
    (hx : ∀ v, (operator + E) (X v) = F v)
    (hr : ‖measured‖ ≤ grid * r.retained.val)
    (ha : ‖(inside 20).comp ((operator + E).comp W - F) - measured‖ ≤ grid * r.assembly.val)
    (ho : ‖(exterior 20).comp ((operator + E).comp W - F)‖ ≤ grid * r.outgoing.val) :
    ‖(inside 3).comp (W - X)‖ ≤ grid * t.val := by
  have he := (residual_budget r e t run).1
  exact (hybrid_block_error 3 16 E hE he (by norm_num) reference_dual F X W hx).trans
    (price r e t run hg hr ha (norm_nonneg _) ho)

end
end Navier.CyclicTail.Lattice

/-- info: 'Navier.CyclicTail.Lattice.cube20_return_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.cube20_return_sound

/-- info: 'Navier.CyclicTail.Lattice.cube20_block_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.cube20_block_sound
