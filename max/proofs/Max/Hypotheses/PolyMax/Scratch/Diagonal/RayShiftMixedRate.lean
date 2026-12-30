import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftMixedCost
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentCap

/-! # First and second derivative bounds from a single signed plan

One absolute constant prices the operator norm and the gap times
the norm of the second derivative. The same rate also works on the
quarter-gap ball with a fixed factor. No choice of a minimum-cost
plan, and no comparison with the unsigned slope, is needed.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftMixedRate

open Electrostatics Resolution.SplitScale Resolution.BranchCuspKernel
open Resolution.BranchCuspImplicit RayShiftMixedCost RaySignedPlan RayMomentField
open Conditioned (slope)

set_option autoImplicit false
noncomputable section

variable {n l : ℕ} [NeZero n] {p : Fin n → Space} {q u : Fin n → ℝ}
  {T : Plan n l} {x y : Space} {C : ℝ}

structure Bounds (C : ℝ) : Prop where
  one : 1 ≤ C
  jac : ∀ {n l : ℕ} [NeZero n] {p : Fin n → Space} {x : Space},
    (∀ i, x ≠ p i) → ∀ u (T : Plan n l), ‖J p (add u T) x‖ ≤ C * cost p u T x
  hess : ∀ {n l : ℕ} [NeZero n] {p : Fin n → Space} {x : Space},
    (∀ i, x ≠ p i) → ∀ u (T : Plan n l),
      gap p x * ‖H p (add u T) x‖ ≤ C * cost p u T x

theorem universal : ∃ C : ℝ, Bounds C := by
  have d := radial_deriv radial
  have h := radial_deriv d
  obtain ⟨A,ap,ha⟩ := sum_bound (k := 0) d
  obtain ⟨B,_,hb⟩ := sum_bound (k := 1) h
  obtain ⟨D,hD⟩ := RayMomentCap.uniform
  let C := max (max A B) D
  have aa : A ≤ C := le_max_of_le_left (le_max_left ..)
  have bb : B ≤ C := le_max_of_le_left (le_max_right ..)
  have dd : D ≤ C := le_max_right ..
  have cp := ap.trans aa
  refine ⟨C,cp,?_,?_⟩
  · intro n l _ p x off u T
    have sn : 0 ≤ slope p u x := Finset.sum_nonneg fun _ _ => by positivity
    have base := ha (sources_deriv radial (sources p u)) off
    rw [pow_zero,one_mul] at base
    have change := hD.first u T off
    rw [cost,mul_add,add_comm]
    exact (norm_le_norm_sub_add (J p (add u T) x) (J p u x)).trans
      (add_le_add (change.trans (mul_le_mul_of_nonneg_right dd (nonneg ..)))
        (base.trans (mul_le_mul_of_nonneg_right aa sn)))
  intro n l _ p x off u T
  have sn : 0 ≤ slope p u x := Finset.sum_nonneg fun _ _ => by positivity
  have base := hb (sources_deriv d (sources_deriv radial (sources p u))) off
  rw [pow_one] at base
  have change := hD.second u T off
  have gp := gap_pos off
  have rate : gap p x * ‖H p (add u T) x - H p u x‖ ≤ C * edges p T x 3 := by
    refine (mul_le_mul_of_nonneg_left
      (change.trans (mul_le_mul_of_nonneg_right dd (nonneg p T x 4))) gp.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (step off T) (zero_le_one.trans cp)
  refine (mul_le_mul_of_nonneg_left
    (norm_le_norm_sub_add (H p (add u T) x) (H p u x)) gp.le).trans ?_
  rw [cost,mul_add,mul_add,add_comm]
  exact add_le_add (base.trans (mul_le_mul_of_nonneg_right bb sn)) rate

theorem positive (b : Bounds C) (root : Nondegenerate p q x) (eq : add u T = q) :
    0 < cost p u T x := by
  have nz : J p q x ≠ 0 := by
    intro zero
    obtain ⟨v,hv⟩ := exists_ne (0 : Space)
    have e : J p q x v = J p q x 0 := by rw [zero]; rfl
    exact hv (root.2.1 e)
  have cap := b.jac root.1.1 u T
  rw [eq] at cap
  exact pos_of_mul_pos_right ((norm_pos_iff.mpr nz).trans_le cap) (zero_le_one.trans b.one)

theorem local_bound (b : Bounds C) (off : ∀ i, x ≠ p i)
    (near : dist x y ≤ gap p x / 4) (eq : add u T = q) :
    gap p x * ‖H p q y‖ ≤ 8 * C * cost p u T x := by
  have h := b.hess (safe off near) u T
  rw [eq] at h
  have hg := mul_le_mul_of_nonneg_right (gaps off near).2 (norm_nonneg (H p q y))
  have hl := mul_le_mul_of_nonneg_left (local_cost off near u T) (zero_le_one.trans b.one)
  linarith only [hg,hl,h]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftMixedRate
