import Navier.AccretiveSchurReturn
import Navier.FourierSchurCapture.Scalar

/-!
# and measured Fourier returns

The capture computes the widened products from the Rust fields. The caller
supplies a common positive grid and bounds for the maps in the declared metric.
-/

namespace Navier.HomPolyCapture.Meaning.FourierSchur

open Aeneas Aeneas.Std NavierFourierSchurCapture
open Navier.FourierSchurCapture
open Navier.AccretiveSchurReturn Navier.SourceAwareSchurReturnHypotheses
open scoped InnerProductSpace

set_option autoImplicit false

noncomputable def value (grid : ℝ) (x : U64) : ℝ := x.val / grid

abbrev DiskCaps := hom_poly.schur.DiskCaps

namespace DiskCaps

variable (p : DiskCaps) (floor target : U64)

def Accepted : Prop :=
  hom_poly.schur.defect p floor target = Result.ok hom_poly.kernel.HomStatus.Ok

theorem accepted_real {grid : ℝ} (hg : 0 < grid) (h : p.Accepted floor target) :
    0 < value grid floor ∧
    value grid p.row * (value grid p.residual + value grid p.port_residual) <
      value grid floor * (value grid target - value grid p.finite) * 2 := by
  have hs := (defect_iff p floor target).mp h
  have ht : p.finite.val ≤ target.val := by
    by_contra! hlt
    simp [Nat.sub_eq_zero_of_le hlt.le] at hs
  have hf : 0 < floor.val := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hs
  have hr := (Nat.cast_lt (α := ℝ)).mpr hs
  push_cast [Nat.cast_sub ht] at hr
  unfold value
  refine ⟨by positivity, ?_⟩
  rw [← add_div, ← sub_div, div_mul_div_comm, div_mul_div_comm, div_mul_eq_mul_div]
  exact (div_lt_div_iff_of_pos_right (by positivity)).mpr hr

/-- Only the center uses the restricted residual. Recovery charges the full tail twice,
once for each independent forcing block. -/
theorem certified {S T : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] [NormedAddCommGroup T] [InnerProductSpace ℝ T] [CompleteSpace T]
    (L : Blocks S T) (A : S →L[ℝ] S) (W : S →L[ℝ] T) (J : T →L[ℝ] T)
    {grid a w M₂ : ℝ} (hg : 0 < grid) (h : p.Accepted floor target)
    (hf : ∀ x, value grid floor * ‖x‖ ^ 2 ≤ ⟪L.H x, x⟫_ℝ)
    (hJ : (A.comp L.B).comp J = A.comp L.B)
    (ha : ‖A‖ ≤ a) (hw : ‖W‖ ≤ w) (hp : ‖A.comp L.B‖ ≤ value grid p.row)
    (hr : ‖L.residual W‖ ≤ value grid p.residual)
    (hj : ‖J.comp (L.residual W)‖ ≤ value grid p.port_residual)
    (he : ‖ContinuousLinearMap.id ℝ S - A.comp (L.D + L.B.comp W)‖ ≤ value grid p.finite)
    (hδ : value grid target < 1)
    (hm : recovery (value grid target) (value grid floor) a w
      (value grid p.row) (value grid p.residual) ≤ M₂) :
    L.Certified A (value grid target) M₂ := by
  obtain ⟨hγ, hs⟩ := p.accepted_real floor target hg h
  refine L.recover A W hγ hf ha hw hp hr ?_ hδ hm
  apply (add_le_add (port_center _ _ _ _ hγ hJ he hp hj) le_rfl).trans_lt
  rw [add_assoc, ← add_div, ← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity)]
  linarith only [hs]

end DiskCaps

abbrev MixedResidualSquares := hom_poly.schur.MixedResidualSquares

namespace MixedResidualSquares

variable (p : MixedResidualSquares) (mass : U64) (gain : U32) (floorSq toleranceSq : U64)

def Accepted : Prop :=
  hom_poly.schur.radius p mass gain floorSq toleranceSq = Result.ok hom_poly.kernel.HomStatus.Ok

theorem accepted_real {grid : ℝ} (hg : 0 < grid) (h : p.Accepted mass gain floorSq toleranceSq) :
    (gain.val : ℝ) ^ 2 * value grid p.dual * value grid p.primal ≤
      mass.val * value grid floorSq * value grid toleranceSq := by
  have hs := (radius_iff p mass gain floorSq toleranceSq).mp h
  unfold value
  rw [← mul_div_assoc ((gain.val : ℝ) ^ 2), ← mul_div_assoc (mass.val : ℝ),
    div_mul_div_comm, div_mul_div_comm]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hs) (by positivity)

/-- Inclusive radius around the signed corrected entry, in weak isometric units. -/
theorem radius {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (H : T ≃L[ℝ] T) (P : Trial ℝ T ℝ) (B : T →L[ℝ] ℝ) (C : ℝ →L[ℝ] T)
    {grid γ ε : ℝ} (hg : 0 < grid) (hγ : 0 < γ) (hε : 0 ≤ ε) (hm : 0 < mass.val)
    (h : p.Accepted mass gain floorSq toleranceSq)
    (hi : ‖H.symm.toContinuousLinearMap‖ ≤ γ⁻¹)
    (hq : ‖P.dual H B‖ ^ 2 ≤ value grid p.dual)
    (hr : ‖P.primal H C‖ ^ 2 ≤ value grid p.primal)
    (hf : value grid floorSq ≤ γ ^ 2) (ht : value grid toleranceSq ≤ ε ^ 2) :
    gain.val * ‖B.comp (H.symm.toContinuousLinearMap.comp C) - P.corrected H B C‖ /
      Real.sqrt mass.val ≤ ε := by
  have hs := p.accepted_real mass gain floorSq toleranceSq hg h
  have hu := P.return_error_bound H B C le_rfl
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right hi (norm_nonneg _)))
  have hprod : (gain.val : ℝ) ^ 2 * ‖P.dual H B‖ ^ 2 * ‖P.primal H C‖ ^ 2 ≤
      mass.val * γ ^ 2 * ε ^ 2 := by
    unfold value at *
    refine le_trans ?_ (hs.trans ?_) <;> gcongr
  apply (sq_le_sq₀ (by positivity) hε).mp
  rw [div_pow, Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
  apply (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg gain.val)) 2).trans
  field_simp
  linarith only [hprod]

end MixedResidualSquares

end Navier.HomPolyCapture.Meaning.FourierSchur

/-- info: 'Navier.HomPolyCapture.Meaning.FourierSchur.DiskCaps.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.FourierSchur.DiskCaps.certified

/-- info: 'Navier.HomPolyCapture.Meaning.FourierSchur.MixedResidualSquares.radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.FourierSchur.MixedResidualSquares.radius
