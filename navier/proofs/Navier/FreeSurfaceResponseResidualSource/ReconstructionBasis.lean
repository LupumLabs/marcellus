import Navier.FreeSurfaceResponseResidualSource.FunsParts.Reconstruction
import Navier.FreeSurfaceResponseSource.Basis

/-! The residual model's actual basis calls are the accepted rational descriptor
calls. Numeric bounds retain the emitted numerator and denominator fields. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.ReconstructionBasis

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

open free_surface.response

private theorem max_same : MAX_VERTICAL = NavierFreeSurfaceResponseSource.free_surface.response.MAX_VERTICAL := by
  rw [MAX_VERTICAL, NavierFreeSurfaceResponseSource.free_surface.response.MAX_VERTICAL]

private theorem table_same : basis.LEGENDRE = NavierFreeSurfaceResponseSource.free_surface.response.basis.LEGENDRE := by
  rw [basis.LEGENDRE, NavierFreeSurfaceResponseSource.free_surface.response.basis.LEGENDRE]

theorem poloidal_same (index depth : Usize) :
    basis.poloidal_coefficient index depth =
      NavierFreeSurfaceResponseSource.free_surface.response.basis.poloidal_coefficient index depth := by
  unfold basis.poloidal_coefficient
    NavierFreeSurfaceResponseSource.free_surface.response.basis.poloidal_coefficient
  rw [max_same, table_same]

theorem transverse_same (index depth : Usize) :
    basis.transverse_coefficient index depth =
      NavierFreeSurfaceResponseSource.free_surface.response.basis.transverse_coefficient index depth := by
  unfold basis.transverse_coefficient
    NavierFreeSurfaceResponseSource.free_surface.response.basis.transverse_coefficient
  rw [max_same, table_same]

def poloidalDescriptor (index : Fin 8) (depth : Fin 10) : basis.RationalCoefficient :=
  Classical.choose (Navier.FreeSurfaceResponseSource.Basis.poloidal_call index depth)

def transverseDescriptor (index : Fin 8) (depth : Fin 9) : basis.RationalCoefficient :=
  Classical.choose (Navier.FreeSurfaceResponseSource.Basis.transverse_call index depth)

theorem poloidal_call (index depth : Usize) (inside : index.val < 8) (bounded : depth.val < 10) :
    basis.poloidal_coefficient index depth =
      ok (some (poloidalDescriptor ⟨index.val, inside⟩ ⟨depth.val, bounded⟩)) := by
  have called := (Classical.choose_spec
    (Navier.FreeSurfaceResponseSource.Basis.poloidal_call ⟨index.val, inside⟩ ⟨depth.val, bounded⟩)).1
  have sameIndex : Navier.FreeSurfaceResponseSource.Basis.argument ⟨index.val, inside⟩ (by decide) = index :=
    UScalar.eq_imp _ _ rfl
  have sameDepth : Navier.FreeSurfaceResponseSource.Basis.argument ⟨depth.val, bounded⟩ (by decide) = depth :=
    UScalar.eq_imp _ _ rfl
  rw [poloidal_same]
  simpa only [sameIndex, sameDepth, poloidalDescriptor] using called

theorem transverse_call (index depth : Usize) (inside : index.val < 8) (bounded : depth.val < 9) :
    basis.transverse_coefficient index depth =
      ok (some (transverseDescriptor ⟨index.val, inside⟩ ⟨depth.val, bounded⟩)) := by
  have called := (Classical.choose_spec
    (Navier.FreeSurfaceResponseSource.Basis.transverse_call ⟨index.val, inside⟩ ⟨depth.val, bounded⟩)).1
  have sameIndex : Navier.FreeSurfaceResponseSource.Basis.argument ⟨index.val, inside⟩ (by decide) = index :=
    UScalar.eq_imp _ _ rfl
  have sameDepth : Navier.FreeSurfaceResponseSource.Basis.argument ⟨depth.val, bounded⟩ (by decide) = depth :=
    UScalar.eq_imp _ _ rfl
  rw [transverse_same]
  simpa only [sameIndex, sameDepth, transverseDescriptor] using called

theorem poloidal_value (index : Fin 8) (depth : Fin 10) :
    Navier.FreeSurfaceResponseSource.Basis.rationalValue (poloidalDescriptor index depth) =
      (Navier.FreeSurfaceResponse.poloidal index).polynomial.coeff depth.val :=
  (Classical.choose_spec (Navier.FreeSurfaceResponseSource.Basis.poloidal_call index depth)).2.2

theorem transverse_value (index : Fin 8) (depth : Fin 9) :
    Navier.FreeSurfaceResponseSource.Basis.rationalValue (transverseDescriptor index depth) =
      (Navier.FreeSurfaceResponse.transversePotential index).polynomial.derivative.coeff depth.val :=
  (Classical.choose_spec (Navier.FreeSurfaceResponseSource.Basis.transverse_call index depth)).2.2

private def small (value : Nat) (bounded : value ≤ 72) : Usize :=
  Usize.ofNatCore value (by scalar_tac)

private theorem add_small (left right : Usize) (bounded : left.val + right.val ≤ 72) :
    left + right = ok (small (left.val + right.val) bounded) := by
  obtain ⟨value, called, same⟩ := spec_imp_exists
    (Usize.add_spec (x := left) (y := right) (by scalar_tac))
  have equal : value = small (left.val + right.val) bounded := UScalar.eq_imp _ _ same
  simpa only [equal] using called

private theorem sub_small (left right : Usize) (bounded : left.val ≤ 72) (ordered : right.val ≤ left.val) :
    left - right = ok (small (left.val - right.val) (by omega)) := by
  obtain ⟨value, called, same⟩ := spec_imp_exists (Usize.sub_spec (x := left) (y := right) ordered)
  have equal : value = small (left.val - right.val) (by omega) := UScalar.eq_imp _ _ same.1
  simpa only [equal] using called

private theorem mul_small (left right : Usize) (bounded : left.val * right.val ≤ 72) :
    left * right = ok (small (left.val * right.val) bounded) := by
  obtain ⟨value, called, same⟩ := spec_imp_exists
    (Usize.mul_spec (x := left) (y := right) (by scalar_tac))
  have equal : value = small (left.val * right.val) bounded := UScalar.eq_imp _ _ same
  simpa only [equal] using called

/-- The source's descriptor denominator divides half the reconstruction scale. -/
private theorem poloidal_returned_bounds (index : Fin 8) (depth : Fin 10)
    (coefficient : basis.RationalCoefficient)
    (called : NavierFreeSurfaceResponseSource.free_surface.response.basis.poloidal_coefficient
      (Navier.FreeSurfaceResponseSource.Basis.argument index (by decide))
      (Navier.FreeSurfaceResponseSource.Basis.argument depth (by decide)) = ok (some coefficient)) :
    -20000 ≤ coefficient.numerator.val ∧ coefficient.numerator.val ≤ 20000 ∧
      0 < coefficient.denominator.val ∧ coefficient.denominator.val ≤ 72 ∧ coefficient.denominator.val ∣ 2520 := by
  fin_cases index <;> fin_cases depth
  all_goals norm_num [NavierFreeSurfaceResponseSource.free_surface.response.basis.poloidal_coefficient,
    NavierFreeSurfaceResponseSource.free_surface.response.MAX_VERTICAL,
    NavierFreeSurfaceResponseSource.free_surface.response.basis.LEGENDRE,
    Navier.FreeSurfaceResponseSource.Basis.argument, add_small, sub_small, mul_small, small, UScalar.eq_equiv,
    Navier.FreeSurfaceResponseSource.Capture.read_array, Navier.FreeSurfaceResponseSource.Capture.arrayAt,
    Array.make, lift, UScalar.cast_val_mod_pow_of_inBounds_eq] at called
  all_goals cases called
  all_goals norm_num

private theorem transverse_returned_bounds (index : Fin 8) (depth : Fin 9)
    (coefficient : basis.RationalCoefficient)
    (called : NavierFreeSurfaceResponseSource.free_surface.response.basis.transverse_coefficient
      (Navier.FreeSurfaceResponseSource.Basis.argument index (by decide))
      (Navier.FreeSurfaceResponseSource.Basis.argument depth (by decide)) = ok (some coefficient)) :
    -20000 ≤ coefficient.numerator.val ∧ coefficient.numerator.val ≤ 20000 ∧
      0 < coefficient.denominator.val ∧ coefficient.denominator.val ≤ 72 ∧ coefficient.denominator.val ∣ 2520 := by
  fin_cases index <;> fin_cases depth
  all_goals norm_num [NavierFreeSurfaceResponseSource.free_surface.response.basis.transverse_coefficient,
    NavierFreeSurfaceResponseSource.free_surface.response.MAX_VERTICAL,
    NavierFreeSurfaceResponseSource.free_surface.response.basis.LEGENDRE,
    Navier.FreeSurfaceResponseSource.Basis.argument, sub_small, small, UScalar.eq_equiv,
    Navier.FreeSurfaceResponseSource.Capture.read_array, Navier.FreeSurfaceResponseSource.Capture.arrayAt,
    Array.make, lift, UScalar.cast_val_mod_pow_of_inBounds_eq] at called
  all_goals cases called
  all_goals norm_num

theorem poloidal_bounds (index : Fin 8) (depth : Fin 10) :
    -20000 ≤ (poloidalDescriptor index depth).numerator.val ∧
      (poloidalDescriptor index depth).numerator.val ≤ 20000 ∧
      0 < (poloidalDescriptor index depth).denominator.val ∧
      (poloidalDescriptor index depth).denominator.val ≤ 72 ∧
      (poloidalDescriptor index depth).denominator.val ∣ 2520 := by
  exact poloidal_returned_bounds index depth _
    (Classical.choose_spec (Navier.FreeSurfaceResponseSource.Basis.poloidal_call index depth)).1

theorem transverse_bounds (index : Fin 8) (depth : Fin 9) :
    -20000 ≤ (transverseDescriptor index depth).numerator.val ∧
      (transverseDescriptor index depth).numerator.val ≤ 20000 ∧
      0 < (transverseDescriptor index depth).denominator.val ∧
      (transverseDescriptor index depth).denominator.val ≤ 72 ∧
      (transverseDescriptor index depth).denominator.val ∣ 2520 := by
  exact transverse_returned_bounds index depth _
    (Classical.choose_spec (Navier.FreeSurfaceResponseSource.Basis.transverse_call index depth)).1

end
end Navier.FreeSurfaceResponseResidualSource.ReconstructionBasis
