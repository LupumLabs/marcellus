import Navier.Analysis.ShearColumnPhaseExchangeTransport
import Navier.Analysis.ShearColumnStencilPrice

/-!
# Orthogonal trial coordinates on the two-roll strip

Multiply the positive vertical sign by i and the negative sign by −i.
Drift and second cosine exchange these coordinates, preserving reality.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased

open Pair Complex
open scoped ComplexConjugate InnerProductSpace

set_option autoImplicit false
noncomputable section

def imagLift : (ℤ → ℝ) →ₗ[ℝ] strip.Field where
  toFun x := WithLp.toLp 2 fun k => (k.val.2 : ℂ) * I * lift x k
  map_add' x y := by ext k; simp [mul_add]
  map_smul' r x := by ext k; simp [Complex.real_smul, mul_left_comm]

theorem imagLift_apply (x : ℤ → ℝ) (k : strip.waves) :
    imagLift x k = (k.val.2 : ℂ) * I * lift x k := rfl

theorem imagGuard (x : ℤ → ℝ) (hx : ∀ j, 6 < |j| → x j = 0)
    (j : strip.waves) (hj : 6 < |j.val.1|) : imagLift x j = 0 := by
  rw [imagLift_apply, guard x hx _ hj, mul_zero]

theorem damping_imagLift (x : ℤ → ℝ) :
    strip.damping (imagLift x) = imagLift (fun j => (j : ℝ)^2 * x j) := by
  apply PiLp.ext
  intro j
  rw [imagLift_apply, ← damping_lift]
  simp [damping, imagLift_apply, Complex.real_smul, mul_left_comm]

theorem imagLift_inner (x y : ℤ → ℝ) :
    ⟪imagLift x, imagLift y⟫_ℝ = ⟪lift x, lift y⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro k _
  induction k using waveCases <;>
    simp [imagLift_apply, real_inner_eq_re_inner ℂ, RCLike.inner_apply, mul_re, mul_im]

theorem lift_imagLift (x y : ℤ → ℝ) : ⟪lift x, imagLift y⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro k _
  induction k using waveCases <;>
    simp only [imagLift_apply, lift_pos, lift_neg] <;>
    simp [real_inner_eq_re_inner ℂ,
      RCLike.inner_apply, mul_re, mul_im] <;> ring

theorem imagLift_lift (x y : ℤ → ℝ) : ⟪imagLift x, lift y⟫_ℝ = 0 :=
  (real_inner_comm _ _).trans (lift_imagLift y x)

def imagRow (c d s : ℝ) (x : ℤ → ℝ) (j : ℤ) :=
  d * x j - c * Real.exp (-4*s) * (x (j+2) + x (j-2))

private theorem positive (a b c d s : ℝ) (x : ℤ → ℝ) (hx : ∀ j, 6 < |j| → x j = 0)
    (j : ℤ) (h : (j,1) ∈ strip.waves) :
    strip.transport (velocity a b c d s) (lift x) ⟨(j,1),h⟩ =
      phase j * transportRow a b s x j + I * (phase j * imagRow c d s x j) := by
  have hc (k : ℤ) : coeff (lift x) (k,1) = phase k * x k := by
    by_cases hk : (k,1) ∈ strip.waves
    · rw [coeff, dif_pos hk, lift_pos]
    have hh : 6 < |k| := by
      simp only [mem_strip, true_or, and_true, not_le] at hk
      omega
    rw [coeff, dif_neg hk, hx _ hh, ofReal_zero, mul_zero]
  rw [transport_coeff]
  simp only [Int.cast_one, one_mul, advection, hc, transportRow, imagRow, phase,
    zpow_add₀ I_ne_zero, zpow_sub₀ I_ne_zero, zpow_ofNat, I_sq, div_eq_mul_inv, inv_neg, inv_one]
  push_cast
  ring_nf
  simp [I_sq]
  ring

theorem transport_lift (a b c d s : ℝ) (x : ℤ → ℝ) (hx : ∀ j, 6 < |j| → x j = 0) :
    strip.transport (velocity a b c d s) (lift x) =
      lift (transportRow a b s x) + imagLift (imagRow c d s x) := by
  apply PiLp.ext
  intro k
  induction k using waveCases with
  | pos j h => simp only [positive _ _ _ _ _ x hx, PiLp.add_apply, imagLift_apply,
      lift_pos, Int.cast_one, one_mul]
  | neg j h =>
    have hj : (j,1) ∈ strip.waves := by simpa only [neg_neg] using strip.flip _ h
    rw [transport_conj _ _ _ hj h, positive _ _ _ _ _ x hx]
    simp only [PiLp.add_apply, imagLift_apply, lift_neg]
    simp

theorem transport_imagLift (a b c d s : ℝ) (x : ℤ → ℝ) (hx : ∀ j, 6 < |j| → x j = 0) :
    strip.transport (velocity a b c d s) (imagLift x) =
      imagLift (transportRow a b s x) - lift (imagRow c d s x) := by
  apply PiLp.ext
  intro k
  have hc (j : ℤ) : coeff (imagLift x) (j,k.val.2) =
      (k.val.2 : ℂ) * I * coeff (lift x) (j,k.val.2) := by
    simp only [coeff]
    split <;> simp [imagLift_apply]
  have rot : strip.transport (velocity a b c d s) (imagLift x) k =
      (k.val.2 : ℂ) * I * strip.transport (velocity a b c d s) (lift x) k := by
    rw [transport_coeff, transport_coeff]
    simp only [advection, hc]
    ring
  rw [rot, transport_lift _ _ _ _ _ x hx]
  induction k using waveCases <;> simp [imagLift_apply, mul_add, ← mul_assoc, I_mul_I] <;> ring

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.transport_lift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.transport_lift

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.transport_imagLift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.transport_imagLift
